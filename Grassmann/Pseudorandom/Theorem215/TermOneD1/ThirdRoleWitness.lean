import Grassmann.Pseudorandom.Theorem215.TermOne.FilteredSourceFrequency

/-!
# Third-role witnesses for Term₁ D1

Part of the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), which bounds `Term₁` of equation (30) (`M₁` paired with
`M₃`) in its static/live form `D1`: the basis-(26) coordinates are split into static coordinates,
held fixed, and live coordinates, the `K_s` variables that are Fourier-expanded. The roles are the
frequency blocks `W, Y, Z, B, P, T, Q, N, S, D, X` of equation (29), grouped into shared, left and
frequency roles. The `K₃` target slices are the live coordinates of the `K₃` variables
`(a, (p+q)_{Δ₀∪Δ₁})`, with each `(p+q)` block read at its `p` copy (`eq29ClearedK3TargetP`, the `K₃TargetP` slice) or
at its `q` copy (`eq29ClearedK3TargetQ`).

A third-role witness for a first/third pair of rank layouts and companion frequencies `T₂, T₄`
is a pair `(shared₃, freq₃)` of roles of the third map whose live frequencies agree with the M₃
live readout of `T₂ + T₄` on the `K₃` target slices. Given the M₁/M₃ live equation, the file
proves:

* the `K₃` source of a witness is the sum of the `K₁`-on-`K₃TargetP` readouts of the two
  first/third roles;
* a witness satisfies the role constraints `termOneD1ThirdRoleConstraint`;
* the witness sum times the live indicator is at most the number of constrained witnesses, and
  that number is `1` when the `Q` and `N` blocks of the two first/third roles agree and `0`
  otherwise.

Statements with the hypothesis `hb : data.form18Basis = data.migratedForm18Basis` assume that
the form-(18) coordinates are those of basis (26).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm

universe v

open Boolean
/--
If `(shared₃, freq₃)` agrees with the M₃ live readout of `T₂ + T₄` on the `K₃TargetP` slice and
the M₁/M₃ live equation holds for the first/third rank layouts, then the `K₃` source
`termOneK3SourceOfRoles shared₃ left₁ freq₃` is the sum of the `K₁`-on-`K₃TargetP` readouts of
`(shared₁, left₁)` and `(shared₂, left₂)`.
-/
theorem MainTheorem.FourierBounds.rankLayoutPair_thirdRoleWitness_imp_m3K3Source_shift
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
    (shared1 shared2 shared3 :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (left1 left2 :
      Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
        data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6)
    (freq1 freq2 freq3 :
      Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
        data.HN.carriers.sigma4)
    (T2 T4 : Fin idx.1 → V)
    (hP :
      ∀ k :
        Eq29.ClearedK3Index data.HN.carriers.sigma1 data.HN.carriers.sigma2
          data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.psi7a
          data.HN.carriers.d0Right data.HN.carriers.delta1,
        termOneThirdLiveFreqOfRoles data shared3 left1 freq3
            (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
              (phi6 := data.HN.carriers.phi6) k) =
          dualFrequencyAction data.m3LiveCoeffMap (fun r => T2 r + T4 r)
            (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
              (phi6 := data.HN.carriers.phi6) k))
    (hlive :
      dualFrequencyAction data.m1LiveCoeffMap
          (fun k =>
            termOneRankLayoutFrequency data pref1 Qt1 shared1 left1 k +
              termOneRankLayoutFrequency data pref2 Qt2 shared2 left2 k) =
        dualFrequencyAction data.m3LiveCoeffMap (fun k => T2 k + T4 k)) :
    termOneK3SourceOfRoles data shared3 left1 freq3 =
      fun k =>
        termOneK1OnK3TargetPOfRoles data shared1 left1 k +
          termOneK1OnK3TargetPOfRoles data shared2 left2 k := by
  classical
  have hshift :=
    MainTheorem.FourierBounds.rankLayoutPair_liveEq_imp_m3K3Source_shift
      data hb pref1 pref2 Qt1 Qt2 shared1 shared2 left1 left2
      freq1 freq2 T2 T4 hlive
  funext k
  calc
    termOneK3SourceOfRoles data shared3 left1 freq3 k =
        termOneThirdLiveFreqOfRoles data shared3 left1 freq3
          (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
            (phi6 := data.HN.carriers.phi6) k) := by
          rw [termOneThirdLiveFreqOfRoles_K3TargetP]
    _ = dualFrequencyAction data.m3LiveCoeffMap (fun r => T2 r + T4 r)
          (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
            (phi6 := data.HN.carriers.phi6) k) := hP k
    _ = dualFrequencyAction data.m3K3SourceMap (fun r => T2 r + T4 r) k := by
          rw [data.dualFrequencyAction_m3LiveCoeffMap_K3TargetP]
    _ = termOneK1OnK3TargetPOfRoles data shared1 left1 k +
          termOneK1OnK3TargetPOfRoles data shared2 left2 k := congrFun hshift k

open Boolean
/--
The role constraints on a third-role witness `(shared₃, freq₃)` for first/third roles
`(shared₁, left₁)` and `(shared₂, left₂)`: the `W`, `Y`, `Z`, `B` slots of the witness are zero,
`left₁` and `left₂` have the same `Q` and `N` blocks, and `D₃ = D₁ + D₂`.
-/
def termOneD1ThirdRoleConstraint
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (shared1 shared2 shared3 :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (left1 left2 :
      Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
        data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6)
    (freq3 :
      Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
        data.HN.carriers.sigma4) : Prop :=
  (∀ i, shared3.W i = 0) ∧ (∀ i, shared3.Y i = 0) ∧
    (∀ i, freq3.Z i = 0) ∧ (∀ i, freq3.B i = 0) ∧
      (∀ i, left1.Q i = left2.Q i) ∧ (∀ i, left1.N i = left2.N i) ∧
        (∀ i, shared3.D i = shared1.D i + shared2.D i)

noncomputable instance termOneD1ThirdRoleConstraint_decidable
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (shared1 shared2 shared3 :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (left1 left2 :
      Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
        data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6)
    (freq3 :
      Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
        data.HN.carriers.sigma4) :
    Decidable (termOneD1ThirdRoleConstraint data shared1 shared2 shared3 left1 left2
      freq3) :=
  Classical.propDecidable _

open Boolean
/--
Under the M₁/M₃ live equation, a third-role witness that agrees with the M₃ live readout of
`T₂ + T₄` on the `K₃TargetP` slice satisfies `termOneD1ThirdRoleConstraint`: its source is the
shifted first-factor overlap, so the seven `K₃` coordinates force the `W,Y,Z,B` slots to vanish,
the `Q,N` blocks to agree and `D₃ = D₁ + D₂`.
-/
theorem MainTheorem.FourierBounds.rankLayoutPair_thirdRoleWitness_constraints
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
    (shared1 shared2 shared3 :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (left1 left2 :
      Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
        data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6)
    (freq1 freq2 freq3 :
      Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
        data.HN.carriers.sigma4)
    (T2 T4 : Fin idx.1 → V)
    (hP :
      ∀ k :
        Eq29.ClearedK3Index data.HN.carriers.sigma1 data.HN.carriers.sigma2
          data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.psi7a
          data.HN.carriers.d0Right data.HN.carriers.delta1,
        termOneThirdLiveFreqOfRoles data shared3 left1 freq3
            (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
              (phi6 := data.HN.carriers.phi6) k) =
          dualFrequencyAction data.m3LiveCoeffMap (fun r => T2 r + T4 r)
            (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
              (phi6 := data.HN.carriers.phi6) k))
    (hlive :
      dualFrequencyAction data.m1LiveCoeffMap
          (fun k =>
            termOneRankLayoutFrequency data pref1 Qt1 shared1 left1 k +
              termOneRankLayoutFrequency data pref2 Qt2 shared2 left2 k) =
        dualFrequencyAction data.m3LiveCoeffMap (fun k => T2 k + T4 k)) :
    termOneD1ThirdRoleConstraint data shared1 shared2 shared3 left1 left2 freq3 := by
  classical
  have hsource :
      (fun k =>
        termOneK1OnK3TargetPOfRoles data shared1 left1 k +
          termOneK1OnK3TargetPOfRoles data shared2 left2 k) =
    termOneK3SourceOfRoles data shared3 left1 freq3 :=
    (MainTheorem.FourierBounds.rankLayoutPair_thirdRoleWitness_imp_m3K3Source_shift
      data hb pref1 pref2 Qt1 Qt2 shared1 shared2 shared3 left1 left2
      freq1 freq2 freq3 T2 T4 hP hlive).symm
  obtain ⟨hW, hY, hZ, hB, hQ, hN, hD⟩ :=
    termOneK1OnK3TargetP_sum_eq_K3SourceOfRoles_constraints data shared1 shared2
      shared3 left1 left2 left1 freq3 hsource
  exact
    ⟨fun i => congrFun hW i, fun i => congrFun hY i, fun i => congrFun hZ i,
      fun i => congrFun hB i, fun i => congrFun hQ i, fun i => congrFun hN i,
      fun i => congrFun hD i⟩

open Boolean
/--
The number of third-role witnesses `(shared₃, freq₃)` (agreeing with the M₃ live readout of
`T₂ + T₄` on both `K₃` target slices `P` and `Q`), times the indicator of the M₁/M₃ live
equation, is at most the number of `(shared₃, freq₃)` satisfying `termOneD1ThirdRoleConstraint`.
-/
theorem MainTheorem.FourierBounds.termOne_D1_thirdRoleWitnessSum_liveIndicator_le_constraintSum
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
    ((∑ shared3 :
          Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
            data.HN.carriers.sigma2 data.HN.carriers.d0Right,
        ∑ freq3 :
          Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
            data.HN.carriers.sigma4,
          if
            (∀ k :
              Eq29.ClearedK3Index data.HN.carriers.sigma1
                data.HN.carriers.sigma2 data.HN.carriers.sigma3 data.HN.carriers.sigma4
                data.HN.carriers.psi7a data.HN.carriers.d0Right
                data.HN.carriers.delta1,
              termOneThirdLiveFreqOfRoles data shared3 left1 freq3
                  (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
                    (phi6 := data.HN.carriers.phi6) k) =
                dualFrequencyAction data.m3LiveCoeffMap (fun r => T2 r + T4 r)
                  (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
                    (phi6 := data.HN.carriers.phi6) k)) ∧
            (∀ k :
              Eq29.ClearedK3Index data.HN.carriers.sigma1
                data.HN.carriers.sigma2 data.HN.carriers.sigma3 data.HN.carriers.sigma4
                data.HN.carriers.psi7a data.HN.carriers.d0Right
                data.HN.carriers.delta1,
              termOneThirdLiveFreqOfRoles data shared3 left1 freq3
                  (eq29ClearedK3TargetQ (phi5 := data.HN.carriers.phi5)
                    (phi6 := data.HN.carriers.phi6) k) =
                dualFrequencyAction data.m3LiveCoeffMap (fun r => T2 r + T4 r)
                  (eq29ClearedK3TargetQ (phi5 := data.HN.carriers.phi5)
                    (phi6 := data.HN.carriers.phi6) k))
          then (1 : ℝ) else 0) *
      (if dualFrequencyAction data.m1LiveCoeffMap
            (fun k =>
              termOneRankLayoutFrequency data pref1 Qt1 shared1 left1 k +
                termOneRankLayoutFrequency data pref2 Qt2 shared2 left2 k) =
          dualFrequencyAction data.m3LiveCoeffMap (fun k => T2 k + T4 k) then
        (1 : ℝ) else 0)) ≤
      ∑ shared3 :
          Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
            data.HN.carriers.sigma2 data.HN.carriers.d0Right,
        ∑ freq3 :
          Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
            data.HN.carriers.sigma4,
          if termOneD1ThirdRoleConstraint data shared1 shared2 shared3 left1 left2
              freq3 then
            (1 : ℝ) else 0 := by
  classical
  by_cases hlive :
      dualFrequencyAction data.m1LiveCoeffMap
          (fun k =>
            termOneRankLayoutFrequency data pref1 Qt1 shared1 left1 k +
              termOneRankLayoutFrequency data pref2 Qt2 shared2 left2 k) =
        dualFrequencyAction data.m3LiveCoeffMap (fun k => T2 k + T4 k)
  · rw [ite_eq_left hlive, mul_one]
    apply Finset.sum_le_sum
    intro shared3 _
    apply Finset.sum_le_sum
    intro freq3 _
    by_cases hrole :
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
                (phi6 := data.HN.carriers.phi6) k))
    · have hconstraint :=
        MainTheorem.FourierBounds.rankLayoutPair_thirdRoleWitness_constraints
          data hb pref1 pref2 Qt1 Qt2 shared1 shared2 shared3 left1 left2
          freq1 freq2 freq3 T2 T4 hrole.1 hlive
      rw [ite_eq_left hrole, ite_eq_left hconstraint]
    · rw [ite_eq_right hrole]
      by_cases hconstraint :
          termOneD1ThirdRoleConstraint data shared1 shared2 shared3 left1 left2 freq3
      · rw [ite_eq_left hconstraint]
        norm_num
      · rw [ite_eq_right hconstraint]
  · rw [ite_eq_right hlive, mul_zero]
    apply Finset.sum_nonneg
    intro shared3 _
    apply Finset.sum_nonneg
    intro freq3 _
    by_cases hconstraint :
        termOneD1ThirdRoleConstraint data shared1 shared2 shared3 left1 left2 freq3
    · rw [ite_eq_left hconstraint]
      norm_num
    · rw [ite_eq_right hconstraint]

open Boolean
/--
The number of `(shared₃, freq₃)` satisfying `termOneD1ThirdRoleConstraint` is `1` if `left₁` and
`left₂` have the same `Q` and `N` blocks, and `0` otherwise: the only constrained witness has zero
`W,Y,Z,B` slots and `D₃ = D₁ + D₂`.
-/
theorem MainTheorem.FourierBounds.termOne_D1_thirdRoleConstraintSum_eq_QNIndicator
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (shared1 shared2 :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (left1 left2 :
      Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
        data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6) :
    (∑ shared3 :
        Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
          data.HN.carriers.sigma2 data.HN.carriers.d0Right,
      ∑ freq3 :
        Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
          data.HN.carriers.sigma4,
        if termOneD1ThirdRoleConstraint data shared1 shared2 shared3 left1 left2
            freq3 then
          (1 : ℝ) else 0) =
      if (∀ i, left1.Q i = left2.Q i) ∧ (∀ i, left1.N i = left2.N i) then
        (1 : ℝ) else 0 := by
  classical
  let P :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right →
      Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
        data.HN.carriers.sigma4 → Prop :=
    fun shared3 freq3 =>
      termOneD1ThirdRoleConstraint data shared1 shared2 shared3 left1 left2 freq3
  have huniq :
      ∀ shared3 freq3 shared3' freq3',
        P shared3 freq3 → P shared3' freq3' → shared3 = shared3' ∧ freq3 = freq3' := by
    intro shared3 freq3 shared3' freq3' h h'
    rcases h with ⟨hW, hY, hZ, hB, hQ, hN, hD⟩
    rcases h' with ⟨hW', hY', hZ', hB', hQ', hN', hD'⟩
    constructor
    · cases shared3 with
      | mk W Y D =>
        cases shared3' with
        | mk W' Y' D' =>
          simp only at hW hY hD hW' hY' hD' ⊢
          have hWeq : W = W' := by
            funext i
            exact (hW i).trans (hW' i).symm
          have hYeq : Y = Y' := by
            funext i
            exact (hY i).trans (hY' i).symm
          have hDeq : D = D' := by
            funext i
            exact (hD i).trans (hD' i).symm
          cases hWeq
          cases hYeq
          cases hDeq
          rfl
    · cases freq3 with
      | mk Z Bfreq =>
        cases freq3' with
        | mk Z' Bfreq' =>
          simp only at hZ hB hZ' hB' ⊢
          have hZeq : Z = Z' := by
            funext i
            exact (hZ i).trans (hZ' i).symm
          have hBeq : Bfreq = Bfreq' := by
            funext i
            exact (hB i).trans (hB' i).symm
          cases hZeq
          cases hBeq
          rfl
  have hsum :
      (∑ shared3 :
          Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
            data.HN.carriers.sigma2 data.HN.carriers.d0Right,
        ∑ freq3 :
          Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
            data.HN.carriers.sigma4,
          if termOneD1ThirdRoleConstraint data shared1 shared2 shared3 left1 left2
              freq3 then
            (1 : ℝ) else 0) =
        if ∃ shared3 :
            Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
              data.HN.carriers.sigma2 data.HN.carriers.d0Right,
          ∃ freq3 :
            Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
              data.HN.carriers.sigma4,
            termOneD1ThirdRoleConstraint data shared1 shared2 shared3 left1 left2
              freq3 then
          (1 : ℝ) else 0 := by
    simpa [P] using sum_pair_indicator_eq_exists_indicator_of_unique P huniq
  rw [hsum]
  have hexists :
      (∃ shared3 :
          Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
            data.HN.carriers.sigma2 data.HN.carriers.d0Right,
        ∃ freq3 :
          Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
            data.HN.carriers.sigma4,
          termOneD1ThirdRoleConstraint data shared1 shared2 shared3 left1 left2
            freq3) ↔
        (∀ i, left1.Q i = left2.Q i) ∧ (∀ i, left1.N i = left2.N i) := by
    constructor
    · rintro ⟨shared3, freq3, hconstraint⟩
      rcases hconstraint with ⟨hW, hY, hZ, hB, hQ, hN, hD⟩
      exact ⟨hQ, hN⟩
    · rintro ⟨hQ, hN⟩
      let shared3 :
          Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
            data.HN.carriers.sigma2 data.HN.carriers.d0Right :=
        { W := 0
          Y := 0
          D := fun i => shared1.D i + shared2.D i }
      let freq3 :
          Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
            data.HN.carriers.sigma4 :=
        { Z := 0
          B := 0 }
      refine ⟨shared3, freq3, ?_⟩
      exact ⟨by simp [shared3], by simp [shared3], by simp [freq3],
        by simp [freq3], hQ, hN, by simp [shared3]⟩
  by_cases hE :
      ∃ shared3 :
        Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
          data.HN.carriers.sigma2 data.HN.carriers.d0Right,
        ∃ freq3 :
          Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
            data.HN.carriers.sigma4,
          termOneD1ThirdRoleConstraint data shared1 shared2 shared3 left1 left2
            freq3
  · have hQN := hexists.mp hE
    rw [ite_eq_left hE, ite_eq_left hQN]
  · have hQN :
        ¬((∀ i, left1.Q i = left2.Q i) ∧ (∀ i, left1.N i = left2.N i)) := by
      intro h
      exact hE (hexists.mpr h)
    rw [ite_eq_right hE, ite_eq_right hQN]



end Grassmann.Pseudorandom
