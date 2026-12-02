import PCP.MRLowDegree.DimensionInduction.Pointwise.FixedCoreAveraging
import Codes.ListDecoding.LocalDecoding
import Codes.ReedMuller.Distance

/-!
# Pointwise full coverage for the fixed-core plane sampler

This file proves the pointwise coverage hypothesis `plowDimFixedCorePointwiseFullCoverage` of the
Lemma 6.3 selection step (Moshkovitz–Raz, *Sub-constant error low degree test of almost-linear
size*) for the fixed-core plane sampler, under a degree bound `m * d0 < |F|` and a numerical
bound on the losses.

The argument has three steps.  First, accepted-explained mass is unchanged when the base point of
a plane sample is moved to the queried point (`plowDimFixedCorePointwiseShift`).  Second, two
distinct candidates of degree at most `m * d0` explain the same shifted sample with probability
at most `m * d0 / |F|` (Schwartz–Zippel), which bounds the overlap of the explanations of a list.
Third, an explanation of the shifted sample is an explanation of the original sample unless the
recovered chart is dependent, which costs the Section 6 degenerate loss.  The main theorem
`plowDimFixedCorePointwiseFullCoverage_of_pointwiseReject_or_originalGood` assumes that `delta`
is at least the Claim 1-to-Claim 2 residual loss plus the overlap bound
`|Good.offDiag| * (m * d0)/|F|` plus the degenerate loss, for every list of at most `2/θ`
candidates.
-/

namespace PCP.MRLowDegree
section
open DHK

open scoped BigOperators
open PCP.MRLowDegree.ReedMuller Probability Codes Codes.ReedMuller

noncomputable section

variable {K F : Type} [Field K] [Field F] [Algebra K F]
variable [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ]
variable {m d0 : ℕ}

/--
Some member of `Good` explains the sample obtained by moving the base point of `sample` to the
point queried at `u`.
-/
def plowDimFixedCorePointwiseShiftedExplained
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (Good : Finset (MvPolynomial (Fin m) F))
    (sample : PlowDimPlanePointSample K F m) (u : Fin 2 → F) : Prop :=
  ListSoundness.goodIndexedEvent Good
    (plowDimPlanePointFixedCoreExplains
      (K := K) (F := F) (m := m) (d0 := d0) B A c)
    (plowDimFixedCorePointwiseShift (K := K) (F := F) (m := m) sample u)

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/-- Successive pointwise base shifts add their bivariate coordinates. -/
theorem plowDimFixedCorePointwiseShift_shift
    (sample : PlowDimPlanePointSample K F m) (u v : Fin 2 → F) :
    plowDimFixedCorePointwiseShift (K := K) (F := F) (m := m)
        (plowDimFixedCorePointwiseShift (K := K) (F := F) (m := m) sample u) v =
      plowDimFixedCorePointwiseShift (K := K) (F := F) (m := m) sample
        (fun i => u i + v i) := by
  rcases sample with ⟨x, y₁, y₂⟩
  apply Prod.ext
  · ext i
    simp [plowDimFixedCorePointwiseShift, plowDimPlanePointQuery,
      spacePointLinearCombination, spacePointCoordinatePlaneParam,
      spacePointBaseCoord, spacePointPlaneDirOne, spacePointPlaneDirTwo,
      Pi.add_apply, Pi.smul_apply]
    ring
  · rfl

omit [Fintype K] [Fintype Fˣ] in
/--
If the recovered chart of a sample is independent and a candidate of degree at most `m * d0`
explains the shifted sample, then it explains the original sample.
-/
theorem plowDimPlanePointFixedCoreExplains_of_shifted_of_not_dependent
    (hm : 0 < m)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (P : MvPolynomial (Fin m) F)
    (sample : PlowDimPlanePointSample K F m) (u : Fin 2 → F)
    (hdegree_lt_one :
      (((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) < 1)
    (hPdeg : P.totalDegree ≤ m * d0)
    (hdep :
      ¬ plowDimFixedCoreRecoveredDependent (K := K) (F := F) (m := m) c sample)
    (hexpl :
      plowDimPlanePointFixedCoreExplains
        (K := K) (F := F) (m := m) (d0 := d0) B A c P
        (plowDimFixedCorePointwiseShift (K := K) (F := F) (m := m) sample u)) :
    plowDimPlanePointFixedCoreExplains
      (K := K) (F := F) (m := m) (d0 := d0) B A c P sample := by
  classical
  let shifted :=
    plowDimFixedCorePointwiseShift (K := K) (F := F) (m := m) sample u
  let Q :=
    deterministicPlanePointOracleOfSpacePointAtCorePatched
      (K := K) (F := F) (m := m) (d0 := d0) B A c sample
  let R :=
    plowDimPlanePointGlobalRestriction (K := K) (F := F) (m := m) P sample
  have hshift_nondep :
      ¬ plowDimFixedCoreRecoveredDependent (K := K) (F := F) (m := m) c shifted := by
    simpa [shifted, plowDimFixedCoreRecoveredDependent_pointwiseShift_iff
      (K := K) (F := F) (m := m) c sample u] using hdep
  have hagree : ∀ v : Fin 2 → F, MvPolynomial.eval v Q = MvPolynomial.eval v R := by
    intro v
    let w : Fin 2 → F := fun i => v i - u i
    have huv : (fun i : Fin 2 => u i + w i) = v := by
      funext i
      simp [w]
    have hshift_w :
        plowDimFixedCorePointwiseShift (K := K) (F := F) (m := m) shifted w =
          plowDimFixedCorePointwiseShift (K := K) (F := F) (m := m) sample v := by
      calc
        plowDimFixedCorePointwiseShift (K := K) (F := F) (m := m) shifted w =
            plowDimFixedCorePointwiseShift (K := K) (F := F) (m := m) sample
              (fun i : Fin 2 => u i + w i) := by
              simpa [shifted] using
                plowDimFixedCorePointwiseShift_shift
                  (K := K) (F := F) (m := m) sample u w
        _ = plowDimFixedCorePointwiseShift (K := K) (F := F) (m := m) sample v := by
              rw [huv]
    have hquery_w :
        plowDimPlanePointQuery (K := K) (F := F) (m := m) shifted w =
          plowDimPlanePointQuery (K := K) (F := F) (m := m) sample v := by
      have hfst := congrArg Prod.fst hshift_w
      simpa [plowDimFixedCorePointwiseShift] using hfst
    have hQ_to_shift :
        MvPolynomial.eval v Q =
          MvPolynomial.eval (plowDimPlanePointParam F)
            (deterministicPlanePointOracleOfSpacePointAtCorePatched
              (K := K) (F := F) (m := m) (d0 := d0) B A c
              (plowDimFixedCorePointwiseShift
                (K := K) (F := F) (m := m) sample v)) := by
      simpa [Q] using
        deterministicPlanePointOracleOfSpacePointAtCorePatched_eval_pointwiseShift_of_not_dependent
          (K := K) (F := F) (m := m) (d0 := d0) B A c sample v hdep
    have hshift_to_Q :
        MvPolynomial.eval w
            (deterministicPlanePointOracleOfSpacePointAtCorePatched
              (K := K) (F := F) (m := m) (d0 := d0) B A c shifted) =
          MvPolynomial.eval (plowDimPlanePointParam F)
            (deterministicPlanePointOracleOfSpacePointAtCorePatched
              (K := K) (F := F) (m := m) (d0 := d0) B A c
              (plowDimFixedCorePointwiseShift
                (K := K) (F := F) (m := m) shifted w)) := by
      exact
        deterministicPlanePointOracleOfSpacePointAtCorePatched_eval_pointwiseShift_of_not_dependent
          (K := K) (F := F) (m := m) (d0 := d0) B A c shifted w hshift_nondep
    have hQrel :
        MvPolynomial.eval v Q =
          MvPolynomial.eval w
            (deterministicPlanePointOracleOfSpacePointAtCorePatched
              (K := K) (F := F) (m := m) (d0 := d0) B A c shifted) := by
      calc
        MvPolynomial.eval v Q =
            MvPolynomial.eval (plowDimPlanePointParam F)
              (deterministicPlanePointOracleOfSpacePointAtCorePatched
                (K := K) (F := F) (m := m) (d0 := d0) B A c
                (plowDimFixedCorePointwiseShift
                  (K := K) (F := F) (m := m) sample v)) := hQ_to_shift
        _ =
            MvPolynomial.eval (plowDimPlanePointParam F)
              (deterministicPlanePointOracleOfSpacePointAtCorePatched
                (K := K) (F := F) (m := m) (d0 := d0) B A c
                (plowDimFixedCorePointwiseShift
                  (K := K) (F := F) (m := m) shifted w)) := by
              rw [← hshift_w]
        _ =
            MvPolynomial.eval w
              (deterministicPlanePointOracleOfSpacePointAtCorePatched
                (K := K) (F := F) (m := m) (d0 := d0) B A c shifted) :=
              hshift_to_Q.symm
    have hRrel :
        MvPolynomial.eval w
            (plowDimPlanePointGlobalRestriction (K := K) (F := F) (m := m) P shifted) =
          MvPolynomial.eval v R := by
      calc
        MvPolynomial.eval w
            (plowDimPlanePointGlobalRestriction (K := K) (F := F) (m := m) P shifted) =
            MvPolynomial.eval
              (plowDimPlanePointQuery (K := K) (F := F) (m := m) shifted w) P :=
              eval_plowDimPlanePointGlobalRestriction_at
                (K := K) (F := F) (m := m) P shifted w
        _ = MvPolynomial.eval
              (plowDimPlanePointQuery (K := K) (F := F) (m := m) sample v) P := by
              rw [hquery_w]
        _ = MvPolynomial.eval v R := by
              rw [eval_plowDimPlanePointGlobalRestriction_at
                (K := K) (F := F) (m := m) P sample v]
    have hexpl_eval :
        MvPolynomial.eval w
            (deterministicPlanePointOracleOfSpacePointAtCorePatched
              (K := K) (F := F) (m := m) (d0 := d0) B A c shifted) =
          MvPolynomial.eval w
            (plowDimPlanePointGlobalRestriction (K := K) (F := F) (m := m) P shifted) := by
      rw [plowDimPlanePointFixedCoreExplains] at hexpl
      rw [hexpl]
    calc
      MvPolynomial.eval v Q =
          MvPolynomial.eval w
            (deterministicPlanePointOracleOfSpacePointAtCorePatched
              (K := K) (F := F) (m := m) (d0 := d0) B A c shifted) := hQrel
      _ =
          MvPolynomial.eval w
            (plowDimPlanePointGlobalRestriction (K := K) (F := F) (m := m) P shifted) :=
            hexpl_eval
      _ = MvPolynomial.eval v R := hRrel
  have hQdeg0 : Q.totalDegree ≤ d0 := by
    exact
      (deterministicPlanePointOracleOfSpacePointAtCorePatched
        (K := K) (F := F) (m := m) (d0 := d0) B A c).degree_le sample
  have hd0_le : d0 ≤ m * d0 := by
    have hm1 : 1 ≤ m := Nat.succ_le_of_lt hm
    simpa using Nat.mul_le_mul_right d0 hm1
  have hQdeg : Q.totalDegree ≤ m * d0 := hQdeg0.trans hd0_le
  have hRdeg : R.totalDegree ≤ m * d0 := by
    exact
      (plowDimPlanePointGlobalRestriction_totalDegree_le
        (K := K) (F := F) (m := m) P sample).trans hPdeg
  have hpred :
      (fun v : Fin 2 → F => MvPolynomial.eval v Q = MvPolynomial.eval v R) =
        (fun _v : Fin 2 → F => True) := by
    funext v
    exact propext ⟨fun _ => True.intro, fun _ => hagree v⟩
  have hprob :
      eventProb (fun v : Fin 2 → F => MvPolynomial.eval v Q = MvPolynomial.eval v R) =
        1 := by
    rw [hpred]
    unfold eventProb Probability.avg
    simp [Finset.sum_const, nsmul_eq_mul]
  have hagree_gt :
      (((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) <
        eventProb (fun v : Fin 2 → F =>
          MvPolynomial.eval v Q = MvPolynomial.eval v R) := by
    rw [hprob]
    exact hdegree_lt_one
  have hpoly : Q = R :=
    lowDegree_eq_of_agreement_eventProb_gt
      (K := F) (n := 2) (d := m * d0) (P := Q) (Q := R)
      hQdeg hRdeg hagree_gt
  rw [plowDimPlanePointFixedCoreExplains]
  exact hpoly

omit [DecidableEq F] [Fintype Fˣ] in
/--
For a fixed bivariate coordinate, the represented point queried by the
pointwise sampler is uniformly distributed over the ambient point space.
-/
theorem eventProb_plowDimPlanePointQuery_eval_eq
    (P Q : MvPolynomial (Fin m) F) (u : Fin 2 → F) :
    eventProb (fun sample : PlowDimPlanePointSample K F m =>
        MvPolynomial.eval
            (plowDimPlanePointQuery (K := K) (F := F) (m := m) sample u) P =
          MvPolynomial.eval
            (plowDimPlanePointQuery (K := K) (F := F) (m := m) sample u) Q) =
      eventProb (fun x : ManifoldAmbient F m =>
        MvPolynomial.eval x P = MvPolynomial.eval x Q) := by
  classical
  let E : PlowDimPlanePointSample K F m → Prop := fun sample =>
    MvPolynomial.eval sample.1 P = MvPolynomial.eval sample.1 Q
  calc
    eventProb (fun sample : PlowDimPlanePointSample K F m =>
        MvPolynomial.eval
            (plowDimPlanePointQuery (K := K) (F := F) (m := m) sample u) P =
          MvPolynomial.eval
            (plowDimPlanePointQuery (K := K) (F := F) (m := m) sample u) Q)
        = eventProb (fun sample : PlowDimPlanePointSample K F m =>
            E (plowDimFixedCorePointwiseShift (K := K) (F := F) (m := m) sample u)) := by
          rfl
    _ = eventProb E :=
        eventProb_plowDimFixedCorePointwiseShift_eq
          (K := K) (F := F) (m := m) E u
    _ = eventProb (fun x : ManifoldAmbient F m =>
          MvPolynomial.eval x P = MvPolynomial.eval x Q) :=
        eventProb_plowDimPlanePoint_base_eq (K := K) (F := F) (m := m)
          (fun x : ManifoldAmbient F m =>
            MvPolynomial.eval x P = MvPolynomial.eval x Q)

omit [DecidableEq F] [Fintype Fˣ] in
/--
Accepted-explained mass is invariant under moving the queried point to the
base point: pointwise acceptance at `u` together with shifted explanation by
`P` has exactly the surface accepted-explained mass of `P`.
-/
theorem eventProb_plowDimFixedCorePointwiseAccept_and_shiftedExplains_eq
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (P : MvPolynomial (Fin m) F) (u : Fin 2 → F) :
    eventProb (fun sample : PlowDimPlanePointSample K F m =>
        plowDimFixedCorePointwiseAccept
            (K := K) (F := F) (m := m) (d0 := d0) B A c sample u ∧
          plowDimPlanePointFixedCoreExplains
            (K := K) (F := F) (m := m) (d0 := d0) B A c P
            (plowDimFixedCorePointwiseShift (K := K) (F := F) (m := m) sample u)) =
      (plowDimLemma9FixedCorePatchedSurface
        (K := K) (F := F) (m := m) (d0 := d0) B A c).acceptExplainedMass P := by
  classical
  let BaseEvent : PlowDimPlanePointSample K F m → Prop := fun sample =>
    plowDimPlanePointAccepts (K := K) (F := F) (m := m) B
        (deterministicPlanePointOracleOfSpacePointAtCorePatched
          (K := K) (F := F) (m := m) (d0 := d0) B A c) sample ∧
      plowDimPlanePointFixedCoreExplains
        (K := K) (F := F) (m := m) (d0 := d0) B A c P sample
  have hpred :
      (fun sample : PlowDimPlanePointSample K F m =>
        plowDimFixedCorePointwiseAccept
            (K := K) (F := F) (m := m) (d0 := d0) B A c sample u ∧
          plowDimPlanePointFixedCoreExplains
            (K := K) (F := F) (m := m) (d0 := d0) B A c P
            (plowDimFixedCorePointwiseShift (K := K) (F := F) (m := m) sample u)) =
        fun sample : PlowDimPlanePointSample K F m =>
          BaseEvent
            (plowDimFixedCorePointwiseShift (K := K) (F := F) (m := m) sample u) := by
    funext sample
    apply propext
    constructor
    · intro hsample
      exact
        ⟨(plowDimFixedCorePointwiseAccept_iff_shifted_base_accept
          (K := K) (F := F) (m := m) (d0 := d0) B A c sample u).1 hsample.1,
          hsample.2⟩
    · intro hsample
      exact
        ⟨(plowDimFixedCorePointwiseAccept_iff_shifted_base_accept
          (K := K) (F := F) (m := m) (d0 := d0) B A c sample u).2 hsample.1,
          hsample.2⟩
  rw [hpred]
  calc
    eventProb (fun sample : PlowDimPlanePointSample K F m =>
        BaseEvent
          (plowDimFixedCorePointwiseShift (K := K) (F := F) (m := m) sample u))
        = eventProb BaseEvent :=
          eventProb_plowDimFixedCorePointwiseShift_eq
            (K := K) (F := F) (m := m) BaseEvent u
    _ =
      (plowDimLemma9FixedCorePatchedSurface
        (K := K) (F := F) (m := m) (d0 := d0) B A c).acceptExplainedMass P := by
        rfl

omit [DecidableEq F] [Fintype Fˣ] in
/--
The summed accepted-explained mass of a list, computed with pointwise acceptance at `u` and
explanation of the shifted sample, equals the summed accepted-explained mass of the surface.
-/
theorem sum_eventProb_plowDimFixedCorePointwiseAccept_and_shiftedExplains_eq
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (Good : Finset (MvPolynomial (Fin m) F)) (u : Fin 2 → F) :
    (∑ P ∈ Good,
        eventProb (fun sample : PlowDimPlanePointSample K F m =>
          plowDimFixedCorePointwiseAccept
              (K := K) (F := F) (m := m) (d0 := d0) B A c sample u ∧
            plowDimPlanePointFixedCoreExplains
              (K := K) (F := F) (m := m) (d0 := d0) B A c P
              (plowDimFixedCorePointwiseShift
                (K := K) (F := F) (m := m) sample u))) =
      ∑ P ∈ Good,
        (plowDimLemma9FixedCorePatchedSurface
          (K := K) (F := F) (m := m) (d0 := d0) B A c).acceptExplainedMass P := by
  classical
  apply Finset.sum_congr rfl
  intro P _hP
  exact eventProb_plowDimFixedCorePointwiseAccept_and_shiftedExplains_eq
    (K := K) (F := F) (m := m) (d0 := d0) B A c P u

omit [DecidableEq F] [Fintype Fˣ] in
/--
A lower bound on the summed accepted-explained mass of the surface gives the same lower bound for
the summed mass computed after the pointwise base shift by `u`.
-/
theorem shifted_sum_acceptExplainedMass_ge_of_residual
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (Good : Finset (MvPolynomial (Fin m) F)) (u : Fin 2 → F) {γ loss : ℝ}
    (hsum :
      γ - loss ≤
        ∑ P ∈ Good,
          (plowDimLemma9FixedCorePatchedSurface
            (K := K) (F := F) (m := m) (d0 := d0) B A c).acceptExplainedMass P) :
    γ - loss ≤
      ∑ P ∈ Good,
        eventProb (fun sample : PlowDimPlanePointSample K F m =>
          plowDimFixedCorePointwiseAccept
              (K := K) (F := F) (m := m) (d0 := d0) B A c sample u ∧
            plowDimPlanePointFixedCoreExplains
              (K := K) (F := F) (m := m) (d0 := d0) B A c P
              (plowDimFixedCorePointwiseShift
                (K := K) (F := F) (m := m) sample u)) := by
  rw [sum_eventProb_plowDimFixedCorePointwiseAccept_and_shiftedExplains_eq
    (K := K) (F := F) (m := m) (d0 := d0) B A c Good u]
  exact hsum

omit [Fintype Fˣ] in
/--
For distinct `P` and `Q` of total degree at most `m * d0`, the probability that a sample is
accepted at `u` and its shifted sample is explained by both `P` and `Q` is at most
`m * d0 / |F|`: on that event the shifted base point is a zero of `P - Q`.
-/
theorem eventProb_pointwise_shiftedExplains_pair_le_degree_div_card
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (P Q : MvPolynomial (Fin m) F) (u : Fin 2 → F)
    (hne : P ≠ Q) (hPdeg : P.totalDegree ≤ m * d0) (hQdeg : Q.totalDegree ≤ m * d0) :
    eventProb (fun sample : PlowDimPlanePointSample K F m =>
        plowDimFixedCorePointwiseAccept
            (K := K) (F := F) (m := m) (d0 := d0) B A c sample u ∧
          plowDimPlanePointFixedCoreExplains
            (K := K) (F := F) (m := m) (d0 := d0) B A c P
            (plowDimFixedCorePointwiseShift (K := K) (F := F) (m := m) sample u) ∧
          plowDimPlanePointFixedCoreExplains
            (K := K) (F := F) (m := m) (d0 := d0) B A c Q
            (plowDimFixedCorePointwiseShift (K := K) (F := F) (m := m) sample u)) ≤
      ((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
  classical
  have hsubset :
      ∀ sample : PlowDimPlanePointSample K F m,
        plowDimFixedCorePointwiseAccept
            (K := K) (F := F) (m := m) (d0 := d0) B A c sample u ∧
          plowDimPlanePointFixedCoreExplains
            (K := K) (F := F) (m := m) (d0 := d0) B A c P
            (plowDimFixedCorePointwiseShift (K := K) (F := F) (m := m) sample u) ∧
          plowDimPlanePointFixedCoreExplains
            (K := K) (F := F) (m := m) (d0 := d0) B A c Q
            (plowDimFixedCorePointwiseShift (K := K) (F := F) (m := m) sample u) →
        MvPolynomial.eval
            (plowDimPlanePointQuery (K := K) (F := F) (m := m) sample u) P =
          MvPolynomial.eval
            (plowDimPlanePointQuery (K := K) (F := F) (m := m) sample u) Q := by
    intro sample hsample
    let shifted :=
      plowDimFixedCorePointwiseShift (K := K) (F := F) (m := m) sample u
    have haccept_shift :
        plowDimPlanePointAccepts (K := K) (F := F) (m := m) B
          (deterministicPlanePointOracleOfSpacePointAtCorePatched
            (K := K) (F := F) (m := m) (d0 := d0) B A c)
          shifted :=
      (plowDimFixedCorePointwiseAccept_iff_shifted_base_accept
        (K := K) (F := F) (m := m) (d0 := d0) B A c sample u).1 hsample.1
    have hPbase :
        B shifted.1 = MvPolynomial.eval shifted.1 P :=
      plowDimPlanePointFixedCoreExplains_accepts_imp_baseAgreement
        (K := K) (F := F) (m := m) (d0 := d0) B A c P shifted
        hsample.2.1 haccept_shift
    have hQbase :
        B shifted.1 = MvPolynomial.eval shifted.1 Q :=
      plowDimPlanePointFixedCoreExplains_accepts_imp_baseAgreement
        (K := K) (F := F) (m := m) (d0 := d0) B A c Q shifted
        hsample.2.2 haccept_shift
    simpa [shifted, plowDimFixedCorePointwiseShift] using hPbase.symm.trans hQbase
  calc
    eventProb (fun sample : PlowDimPlanePointSample K F m =>
        plowDimFixedCorePointwiseAccept
            (K := K) (F := F) (m := m) (d0 := d0) B A c sample u ∧
          plowDimPlanePointFixedCoreExplains
            (K := K) (F := F) (m := m) (d0 := d0) B A c P
            (plowDimFixedCorePointwiseShift (K := K) (F := F) (m := m) sample u) ∧
          plowDimPlanePointFixedCoreExplains
            (K := K) (F := F) (m := m) (d0 := d0) B A c Q
            (plowDimFixedCorePointwiseShift (K := K) (F := F) (m := m) sample u))
        ≤ eventProb (fun sample : PlowDimPlanePointSample K F m =>
            MvPolynomial.eval
                (plowDimPlanePointQuery (K := K) (F := F) (m := m) sample u) P =
              MvPolynomial.eval
                (plowDimPlanePointQuery (K := K) (F := F) (m := m) sample u) Q) :=
          eventProb_mono hsubset
    _ = eventProb (fun x : ManifoldAmbient F m =>
          MvPolynomial.eval x P = MvPolynomial.eval x Q) :=
          eventProb_plowDimPlanePointQuery_eval_eq
            (K := K) (F := F) (m := m) P Q u
    _ ≤ ((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) :=
          ReedMuller.distance_eventProb_le
            (K := F) (n := m) (d := m * d0) (P := P) (Q := Q)
            hne hPdeg hQdeg

omit [Fintype Fˣ] in
/--
The summed pairwise overlaps of shifted accepted explanations over `Good.offDiag` are at most
`|Good.offDiag| * (m*d0)/|F|`.
-/
theorem sum_offDiag_pointwise_shiftedExplains_pair_le_card_mul_degree_div_card
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (Good : Finset (MvPolynomial (Fin m) F)) (u : Fin 2 → F)
    (hdegree :
      ∀ P : MvPolynomial (Fin m) F, P ∈ Good → P.totalDegree ≤ m * d0) :
    (∑ pair ∈ Good.offDiag,
        eventProb (fun sample : PlowDimPlanePointSample K F m =>
          plowDimFixedCorePointwiseAccept
              (K := K) (F := F) (m := m) (d0 := d0) B A c sample u ∧
            plowDimPlanePointFixedCoreExplains
              (K := K) (F := F) (m := m) (d0 := d0) B A c pair.1
              (plowDimFixedCorePointwiseShift
                (K := K) (F := F) (m := m) sample u) ∧
            plowDimPlanePointFixedCoreExplains
              (K := K) (F := F) (m := m) (d0 := d0) B A c pair.2
              (plowDimFixedCorePointwiseShift
                (K := K) (F := F) (m := m) sample u))) ≤
      (Good.offDiag.card : ℝ) * (((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) := by
  classical
  calc
    (∑ pair ∈ Good.offDiag,
        eventProb (fun sample : PlowDimPlanePointSample K F m =>
          plowDimFixedCorePointwiseAccept
              (K := K) (F := F) (m := m) (d0 := d0) B A c sample u ∧
            plowDimPlanePointFixedCoreExplains
              (K := K) (F := F) (m := m) (d0 := d0) B A c pair.1
              (plowDimFixedCorePointwiseShift
                (K := K) (F := F) (m := m) sample u) ∧
            plowDimPlanePointFixedCoreExplains
              (K := K) (F := F) (m := m) (d0 := d0) B A c pair.2
              (plowDimFixedCorePointwiseShift
                (K := K) (F := F) (m := m) sample u)))
        ≤ ∑ _pair ∈ Good.offDiag,
            (((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) := by
          apply Finset.sum_le_sum
          intro pair hpair
          have hmem := Finset.mem_offDiag.1 hpair
          exact
            eventProb_pointwise_shiftedExplains_pair_le_degree_div_card
              (K := K) (F := F) (m := m) (d0 := d0) B A c pair.1 pair.2 u
              hmem.2.2 (hdegree pair.1 hmem.1) (hdegree pair.2 hmem.2.1)
    _ = (Good.offDiag.card : ℝ) *
          (((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) := by
          simp [nsmul_eq_mul]

section FiniteBookkeeping

variable {Ω ι : Type*} [Fintype Ω] [DecidableEq ι]

/--
The sum over `Good` of the accepted explanation masses is at most the probability that the sample
is accepted and explained by some member of `Good`, plus the summed overlaps over ordered pairs
of distinct members.
-/
theorem sum_eventProb_accept_explains_le_accept_goodIndexed_add_offDiag
    (Good : Finset ι) (Accept : Ω → Prop) (Explains : ι → Ω → Prop) :
    (∑ i ∈ Good, eventProb (fun ω : Ω => Accept ω ∧ Explains i ω)) ≤
      eventProb (fun ω : Ω =>
        Accept ω ∧ ListSoundness.goodIndexedEvent Good Explains ω) +
        ∑ pair ∈ Good.offDiag,
          eventProb (fun ω : Ω =>
            Accept ω ∧ Explains pair.1 ω ∧ Explains pair.2 ω) := by
  classical
  have hpoint :
      ∀ ω : Ω,
        (∑ i ∈ Good, Agreement.propIndicator (Accept ω ∧ Explains i ω)) ≤
          Agreement.propIndicator
              (Accept ω ∧ ListSoundness.goodIndexedEvent Good Explains ω) +
            (∑ pair ∈ Good.offDiag,
              Agreement.propIndicator
                (Accept ω ∧ Explains pair.1 ω ∧ Explains pair.2 ω)) := by
    intro ω
    let Active : Finset ι := Good.filter fun i => Accept ω ∧ Explains i ω
    have hsingle :
        (∑ i ∈ Good, Agreement.propIndicator (Accept ω ∧ Explains i ω)) =
          (Active.card : ℝ) := by
      rw [Finset.card_filter]
      rw [Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro i _hi
      by_cases h : Accept ω ∧ Explains i ω <;> simp [Agreement.propIndicator, h]
    have hfilter :
        Good.offDiag.filter
            (fun pair : ι × ι => Accept ω ∧ Explains pair.1 ω ∧ Explains pair.2 ω) =
          Active.offDiag := by
      ext pair
      simp only [Finset.mem_filter, Finset.mem_offDiag]
      simp [Active]
      tauto
    have hpair :
        (∑ pair ∈ Good.offDiag,
            Agreement.propIndicator
              (Accept ω ∧ Explains pair.1 ω ∧ Explains pair.2 ω)) =
          (Active.offDiag.card : ℝ) := by
      rw [← hfilter]
      rw [Finset.card_filter]
      rw [Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro pair _hpair
      by_cases h : Accept ω ∧ Explains pair.1 ω ∧ Explains pair.2 ω <;>
        simp [Agreement.propIndicator, h]
    by_cases hzero : Active.card = 0
    · have hnot :
          ¬ (Accept ω ∧ ListSoundness.goodIndexedEvent Good Explains ω) := by
        intro hgood
        rcases hgood.2 with ⟨i, hi, hEi⟩
        have hiActive : i ∈ Active := by
          simp [Active, hi, hgood.1, hEi]
        have hpos : 0 < Active.card := Finset.card_pos.mpr ⟨i, hiActive⟩
        omega
      have hsingle_zero :
          (∑ i ∈ Good, Agreement.propIndicator (Accept ω ∧ Explains i ω)) = 0 := by
        rw [hsingle, hzero]
        norm_num
      have hpair_nonneg :
          0 ≤
            (∑ pair ∈ Good.offDiag,
              Agreement.propIndicator
                (Accept ω ∧ Explains pair.1 ω ∧ Explains pair.2 ω)) := by
        rw [hpair]
        positivity
      calc
        (∑ i ∈ Good, Agreement.propIndicator (Accept ω ∧ Explains i ω)) = 0 :=
          hsingle_zero
        _ ≤ 0 +
            (∑ pair ∈ Good.offDiag,
              Agreement.propIndicator
                (Accept ω ∧ Explains pair.1 ω ∧ Explains pair.2 ω)) := by
              linarith
        _ =
            Agreement.propIndicator
                (Accept ω ∧ ListSoundness.goodIndexedEvent Good Explains ω) +
              (∑ pair ∈ Good.offDiag,
                Agreement.propIndicator
                  (Accept ω ∧ Explains pair.1 ω ∧ Explains pair.2 ω)) := by
              simp [Agreement.propIndicator, hnot]
    · have hpos : 0 < Active.card := Nat.pos_of_ne_zero hzero
      rcases Finset.card_pos.mp hpos with ⟨i, hiActive⟩
      have hmem : i ∈ Good ∧ Accept ω ∧ Explains i ω := by
        simpa [Active] using hiActive
      have hgood :
          Accept ω ∧ ListSoundness.goodIndexedEvent Good Explains ω :=
        ⟨hmem.2.1, ⟨i, hmem.1, hmem.2.2⟩⟩
      have hoff :
          (Active.offDiag.card : ℝ) =
            (Active.card : ℝ) ^ (2 : ℕ) - (Active.card : ℝ) := by
        rw [Finset.offDiag_card]
        rw [Nat.cast_sub]
        · rw [Nat.cast_mul]
          ring
        · exact Nat.le_mul_self Active.card
      have hcard_ge_one : 1 ≤ (Active.card : ℝ) := by
        exact_mod_cast hpos
      have hmain :
          (Active.card : ℝ) ≤ 1 + (Active.offDiag.card : ℝ) := by
        rw [hoff]
        nlinarith
      calc
        (∑ i ∈ Good, Agreement.propIndicator (Accept ω ∧ Explains i ω)) =
            (Active.card : ℝ) := hsingle
        _ ≤ 1 + (Active.offDiag.card : ℝ) := hmain
        _ =
            Agreement.propIndicator
                (Accept ω ∧ ListSoundness.goodIndexedEvent Good Explains ω) +
              (∑ pair ∈ Good.offDiag,
                Agreement.propIndicator
                  (Accept ω ∧ Explains pair.1 ω ∧ Explains pair.2 ω)) := by
              rw [hpair]
              simp [Agreement.propIndicator, hgood]
  calc
    (∑ i ∈ Good, eventProb (fun ω : Ω => Accept ω ∧ Explains i ω))
        = Probability.avg
            (fun ω : Ω =>
              ∑ i ∈ Good, Agreement.propIndicator (Accept ω ∧ Explains i ω)) := by
          rw [HadLintest.sum_eventProb_eq_avg_sum]
    _ ≤ Probability.avg
          (fun ω : Ω =>
            Agreement.propIndicator
                (Accept ω ∧ ListSoundness.goodIndexedEvent Good Explains ω) +
              (∑ pair ∈ Good.offDiag,
                Agreement.propIndicator
                  (Accept ω ∧ Explains pair.1 ω ∧ Explains pair.2 ω))) :=
          Probability.avg_le_avg' hpoint
    _ =
        eventProb (fun ω : Ω =>
          Accept ω ∧ ListSoundness.goodIndexedEvent Good Explains ω) +
          ∑ pair ∈ Good.offDiag,
            eventProb (fun ω : Ω =>
              Accept ω ∧ Explains pair.1 ω ∧ Explains pair.2 ω) := by
          have hfirst :
              Probability.avg (fun ω : Ω =>
                  Agreement.propIndicator
                    (Accept ω ∧ ListSoundness.goodIndexedEvent Good Explains ω)) =
                eventProb (fun ω : Ω =>
                  Accept ω ∧ ListSoundness.goodIndexedEvent Good Explains ω) := rfl
          have hsecond :
              Probability.avg
                  (fun ω : Ω =>
                    ∑ pair ∈ Good.offDiag,
                      Agreement.propIndicator
                        (Accept ω ∧ Explains pair.1 ω ∧ Explains pair.2 ω)) =
                ∑ pair ∈ Good.offDiag,
                  eventProb (fun ω : Ω =>
                    Accept ω ∧ Explains pair.1 ω ∧ Explains pair.2 ω) := by
            let PairEvent : ι → Ω → Prop := fun i ω => Accept ω ∧ Explains i ω
            have havg_eq :
                Probability.avg
                    (fun ω : Ω =>
                      ∑ pair ∈ Good.offDiag,
                        Agreement.propIndicator
                          (Accept ω ∧ Explains pair.1 ω ∧ Explains pair.2 ω)) =
                  Probability.avg
                    (fun ω : Ω =>
                      ∑ pair ∈ Good.offDiag,
                        Agreement.propIndicator
                          (PairEvent pair.1 ω ∧ PairEvent pair.2 ω)) := by
              apply Probability.avg_eq_of_const
              intro ω
              apply Finset.sum_congr rfl
              intro pair _hpair
              apply congrArg Agreement.propIndicator
              exact propext ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.1, h.2.2⟩,
                fun h => ⟨h.1.1, h.1.2, h.2.2⟩⟩
            have hsum_eq :
                (∑ pair ∈ Good.offDiag,
                    eventProb (fun ω : Ω =>
                      PairEvent pair.1 ω ∧ PairEvent pair.2 ω)) =
                  ∑ pair ∈ Good.offDiag,
                    eventProb (fun ω : Ω =>
                      Accept ω ∧ Explains pair.1 ω ∧ Explains pair.2 ω) := by
              apply Finset.sum_congr rfl
              intro pair _hpair
              apply congrArg eventProb
              funext ω
              exact propext ⟨fun h => ⟨h.1.1, h.1.2, h.2.2⟩,
                fun h => ⟨⟨h.1, h.2.1⟩, h.1, h.2.2⟩⟩
            rw [havg_eq]
            rw [← HadLintest.sum_offDiag_eventProb_eq_avg_sum
              (s := Good) (P := PairEvent)]
            exact hsum_eq
          rw [avg_add, hfirst, hsecond]

end FiniteBookkeeping

section CoverageBookkeeping

variable {Ω : Type*} [Fintype Ω]

/-- `Pr[Accept ∧ ¬ Good] = Pr[Accept] - Pr[Accept ∧ Good]`. -/
theorem eventProb_accept_and_not_good_eq_sub
    (Accept Good : Ω → Prop) :
    eventProb (fun ω : Ω => Accept ω ∧ ¬ Good ω) =
      eventProb Accept - eventProb (fun ω : Ω => Accept ω ∧ Good ω) := by
  classical
  change
    Probability.avg (fun ω : Ω => Agreement.propIndicator (Accept ω ∧ ¬ Good ω)) =
      Probability.avg (fun ω : Ω => Agreement.propIndicator (Accept ω)) -
        Probability.avg (fun ω : Ω => Agreement.propIndicator (Accept ω ∧ Good ω))
  unfold Probability.avg
  have hpoint :
      ∀ ω : Ω,
        Agreement.propIndicator (Accept ω ∧ ¬ Good ω) =
          Agreement.propIndicator (Accept ω) -
            Agreement.propIndicator (Accept ω ∧ Good ω) := by
    intro ω
    by_cases hA : Accept ω <;> by_cases hG : Good ω <;>
      simp [Agreement.propIndicator, hA, hG]
  calc
    (∑ ω : Ω, Agreement.propIndicator (Accept ω ∧ ¬ Good ω)) /
        (Fintype.card Ω : ℝ)
        =
      (∑ ω : Ω,
          (Agreement.propIndicator (Accept ω) -
            Agreement.propIndicator (Accept ω ∧ Good ω))) /
        (Fintype.card Ω : ℝ) := by
          congr 1
          apply Finset.sum_congr rfl
          intro ω _hω
          rw [hpoint]
    _ =
      (∑ ω : Ω, Agreement.propIndicator (Accept ω)) / (Fintype.card Ω : ℝ) -
        (∑ ω : Ω, Agreement.propIndicator (Accept ω ∧ Good ω)) /
          (Fintype.card Ω : ℝ) := by
          rw [Finset.sum_sub_distrib]
          ring

variable [Nonempty Ω]

/--
If accepted-good mass is within `delta` of all accepted mass, then the
reject-or-good coverage event has probability at least `1 - delta`.
-/
theorem eventProb_not_accept_or_good_ge_of_accept_sub_le
    (Accept Good : Ω → Prop) {mu delta : ℝ}
    (hAccept : eventProb Accept = mu)
    (hGood : mu - delta ≤ eventProb (fun ω : Ω => Accept ω ∧ Good ω)) :
    1 - delta ≤ eventProb (fun ω : Ω => ¬ Accept ω ∨ Good ω) := by
  classical
  let Cover : Ω → Prop := fun ω => ¬ Accept ω ∨ Good ω
  let Bad : Ω → Prop := fun ω => Accept ω ∧ ¬ Good ω
  have hbad_eq :
      eventProb Bad = eventProb Accept - eventProb (fun ω : Ω => Accept ω ∧ Good ω) := by
    simpa [Bad] using eventProb_accept_and_not_good_eq_sub Accept Good
  have hbad_le : eventProb Bad ≤ delta := by
    rw [hbad_eq, hAccept]
    linarith
  have hnot : (fun ω : Ω => ¬ Cover ω) = Bad := by
    funext ω
    apply propext
    constructor
    · intro hω
      by_cases hA : Accept ω
      · exact ⟨hA, by
          intro hG
          exact hω (Or.inr hG)⟩
      · exact False.elim (hω (Or.inl hA))
    · intro hω hCover
      rcases hCover with hnotA | hG
      · exact hnotA hω.1
      · exact hω.2 hG
  have hcomp := eventProb_not_eq_one_sub Cover
  rw [← hnot] at hbad_le
  rw [hcomp] at hbad_le
  linarith

end CoverageBookkeeping

omit [Fintype Fˣ] in
/--
For fixed `u`, the probability of pointwise acceptance with a shifted explanation by `Good` is at
least the lower bound on the summed accepted-explained mass minus the overlap bound
`|Good.offDiag| * (m*d0)/|F|`.
-/
theorem eventProb_pointwiseAccept_and_shiftedGood_ge_sub_offDiag
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (Good : Finset (MvPolynomial (Fin m) F)) (u : Fin 2 → F)
    {γ loss : ℝ}
    (hdegree :
      ∀ P : MvPolynomial (Fin m) F, P ∈ Good → P.totalDegree ≤ m * d0)
    (hsum :
      γ - loss ≤
        ∑ P ∈ Good,
          (plowDimLemma9FixedCorePatchedSurface
            (K := K) (F := F) (m := m) (d0 := d0) B A c).acceptExplainedMass P) :
    γ - loss -
        (Good.offDiag.card : ℝ) * (((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) ≤
      eventProb (fun sample : PlowDimPlanePointSample K F m =>
        plowDimFixedCorePointwiseAccept
            (K := K) (F := F) (m := m) (d0 := d0) B A c sample u ∧
          plowDimFixedCorePointwiseShiftedExplained
            (K := K) (F := F) (m := m) (d0 := d0) B A c Good sample u) := by
  classical
  let Accept : PlowDimPlanePointSample K F m → Prop := fun sample =>
    plowDimFixedCorePointwiseAccept
      (K := K) (F := F) (m := m) (d0 := d0) B A c sample u
  let Explains : MvPolynomial (Fin m) F → PlowDimPlanePointSample K F m → Prop :=
    fun P sample =>
      plowDimPlanePointFixedCoreExplains
        (K := K) (F := F) (m := m) (d0 := d0) B A c P
        (plowDimFixedCorePointwiseShift (K := K) (F := F) (m := m) sample u)
  have hshift_sum :
      γ - loss ≤
        ∑ P ∈ Good, eventProb (fun sample : PlowDimPlanePointSample K F m =>
          Accept sample ∧ Explains P sample) := by
    simpa [Accept, Explains] using
      shifted_sum_acceptExplainedMass_ge_of_residual
        (K := K) (F := F) (m := m) (d0 := d0) B A c Good u hsum
  have hunion_upper :
      (∑ P ∈ Good, eventProb (fun sample : PlowDimPlanePointSample K F m =>
          Accept sample ∧ Explains P sample)) ≤
        eventProb (fun sample : PlowDimPlanePointSample K F m =>
          Accept sample ∧ ListSoundness.goodIndexedEvent Good Explains sample) +
          ∑ pair ∈ Good.offDiag,
            eventProb (fun sample : PlowDimPlanePointSample K F m =>
              Accept sample ∧ Explains pair.1 sample ∧ Explains pair.2 sample) :=
    sum_eventProb_accept_explains_le_accept_goodIndexed_add_offDiag
      Good Accept Explains
  have hpair :
      (∑ pair ∈ Good.offDiag,
          eventProb (fun sample : PlowDimPlanePointSample K F m =>
            Accept sample ∧ Explains pair.1 sample ∧ Explains pair.2 sample)) ≤
        (Good.offDiag.card : ℝ) *
          (((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) := by
    simpa [Accept, Explains] using
      sum_offDiag_pointwise_shiftedExplains_pair_le_card_mul_degree_div_card
        (K := K) (F := F) (m := m) (d0 := d0) B A c Good u hdegree
  have hmain :
      γ - loss ≤
        eventProb (fun sample : PlowDimPlanePointSample K F m =>
          Accept sample ∧ ListSoundness.goodIndexedEvent Good Explains sample) +
          (Good.offDiag.card : ℝ) *
            (((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) := by
    linarith
  change
    γ - loss -
        (Good.offDiag.card : ℝ) * (((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) ≤
      eventProb (fun sample : PlowDimPlanePointSample K F m =>
        Accept sample ∧ ListSoundness.goodIndexedEvent Good Explains sample)
  linarith

omit [DecidableEq F] [Fintype Fˣ] in
/--
The probability that a sample is accepted at `u`, its shifted sample is explained by `Good`, and
the original sample is not, is at most the Section 6 degenerate loss: by
`plowDimPlanePointFixedCoreExplains_of_shifted_of_not_dependent` this event forces a dependent
recovered chart.
-/
theorem eventProb_pointwiseAccept_shiftedGood_not_originalGood_le_degenerateLoss
    (hm : 0 < m)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (Good : Finset (MvPolynomial (Fin m) F)) (u : Fin 2 → F)
    (hdegree_lt_one :
      (((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) < 1)
    (hdegree :
      ∀ P : MvPolynomial (Fin m) F, P ∈ Good → P.totalDegree ≤ m * d0) :
    eventProb (fun sample : PlowDimPlanePointSample K F m =>
        plowDimFixedCorePointwiseAccept
            (K := K) (F := F) (m := m) (d0 := d0) B A c sample u ∧
          plowDimFixedCorePointwiseShiftedExplained
            (K := K) (F := F) (m := m) (d0 := d0) B A c Good sample u ∧
          ¬ ListSoundness.goodIndexedEvent Good
            (plowDimPlanePointFixedCoreExplains
              (K := K) (F := F) (m := m) (d0 := d0) B A c)
            sample) ≤
      plowDimSection6FixedCoreDegenerateLoss K F m := by
  classical
  have hsubset :
      ∀ sample : PlowDimPlanePointSample K F m,
        plowDimFixedCorePointwiseAccept
            (K := K) (F := F) (m := m) (d0 := d0) B A c sample u ∧
          plowDimFixedCorePointwiseShiftedExplained
            (K := K) (F := F) (m := m) (d0 := d0) B A c Good sample u ∧
          ¬ ListSoundness.goodIndexedEvent Good
            (plowDimPlanePointFixedCoreExplains
              (K := K) (F := F) (m := m) (d0 := d0) B A c)
            sample →
        plowDimFixedCoreRecoveredDependent (K := K) (F := F) (m := m) c sample := by
    intro sample hsample
    by_contra hnondep
    rcases hsample.2.1 with ⟨P, hPmem, hPshift⟩
    have hPorig :
        plowDimPlanePointFixedCoreExplains
          (K := K) (F := F) (m := m) (d0 := d0) B A c P sample :=
      plowDimPlanePointFixedCoreExplains_of_shifted_of_not_dependent
        (K := K) (F := F) (m := m) (d0 := d0) hm
        B A c P sample u hdegree_lt_one (hdegree P hPmem) hnondep hPshift
    exact hsample.2.2 ⟨P, hPmem, hPorig⟩
  calc
    eventProb (fun sample : PlowDimPlanePointSample K F m =>
        plowDimFixedCorePointwiseAccept
            (K := K) (F := F) (m := m) (d0 := d0) B A c sample u ∧
          plowDimFixedCorePointwiseShiftedExplained
            (K := K) (F := F) (m := m) (d0 := d0) B A c Good sample u ∧
          ¬ ListSoundness.goodIndexedEvent Good
            (plowDimPlanePointFixedCoreExplains
              (K := K) (F := F) (m := m) (d0 := d0) B A c)
            sample)
        ≤ eventProb (fun sample : PlowDimPlanePointSample K F m =>
            plowDimFixedCoreRecoveredDependent (K := K) (F := F) (m := m) c sample) :=
          eventProb_mono hsubset
    _ ≤ plowDimSection6FixedCoreDegenerateLoss K F m := by
          simpa [plowDimFixedCoreRecoveredDependent,
            plowDimSection6FixedCoreSampleNondegenerate] using
            plowDimSection6FixedCoreSampleDegenerate_le_degenerateLoss
              (K := K) (F := F) (m := m) hm c

omit [Fintype Fˣ] in
/--
For fixed `u`, the probability that a sample is accepted at `u` and the original sample is
explained by `Good` is at least `γ - loss` minus the overlap bound and the degenerate loss, given
that the summed accepted-explained mass of `Good` is at least `γ - loss`.
-/
theorem eventProb_pointwiseAccept_and_originalGood_ge
    (hm : 0 < m)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (Good : Finset (MvPolynomial (Fin m) F)) (u : Fin 2 → F)
    {γ loss : ℝ}
    (hdegree_lt_one :
      (((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) < 1)
    (hdegree :
      ∀ P : MvPolynomial (Fin m) F, P ∈ Good → P.totalDegree ≤ m * d0)
    (hsum :
      γ - loss ≤
        ∑ P ∈ Good,
          (plowDimLemma9FixedCorePatchedSurface
            (K := K) (F := F) (m := m) (d0 := d0) B A c).acceptExplainedMass P) :
    γ - loss -
        (Good.offDiag.card : ℝ) * (((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) -
        plowDimSection6FixedCoreDegenerateLoss K F m ≤
      eventProb (fun sample : PlowDimPlanePointSample K F m =>
        plowDimFixedCorePointwiseAccept
            (K := K) (F := F) (m := m) (d0 := d0) B A c sample u ∧
          ListSoundness.goodIndexedEvent Good
            (plowDimPlanePointFixedCoreExplains
              (K := K) (F := F) (m := m) (d0 := d0) B A c)
            sample) := by
  classical
  let ShiftedGood : PlowDimPlanePointSample K F m → Prop := fun sample =>
    plowDimFixedCorePointwiseShiftedExplained
      (K := K) (F := F) (m := m) (d0 := d0) B A c Good sample u
  let OriginalGood : PlowDimPlanePointSample K F m → Prop := fun sample =>
    ListSoundness.goodIndexedEvent Good
      (plowDimPlanePointFixedCoreExplains
        (K := K) (F := F) (m := m) (d0 := d0) B A c)
      sample
  let Accept : PlowDimPlanePointSample K F m → Prop := fun sample =>
    plowDimFixedCorePointwiseAccept
      (K := K) (F := F) (m := m) (d0 := d0) B A c sample u
  have hshift :
      γ - loss -
          (Good.offDiag.card : ℝ) * (((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) ≤
        eventProb (fun sample : PlowDimPlanePointSample K F m =>
          Accept sample ∧ ShiftedGood sample) := by
    simpa [Accept, ShiftedGood] using
      eventProb_pointwiseAccept_and_shiftedGood_ge_sub_offDiag
        (K := K) (F := F) (m := m) (d0 := d0)
        B A c Good u hdegree hsum
  have hleak :
      eventProb (fun sample : PlowDimPlanePointSample K F m =>
          Accept sample ∧ ShiftedGood sample ∧ ¬ OriginalGood sample) ≤
        plowDimSection6FixedCoreDegenerateLoss K F m := by
    simpa [Accept, ShiftedGood, OriginalGood] using
      eventProb_pointwiseAccept_shiftedGood_not_originalGood_le_degenerateLoss
        (K := K) (F := F) (m := m) (d0 := d0)
        hm B A c Good u hdegree_lt_one hdegree
  have hcover :
      ∀ sample : PlowDimPlanePointSample K F m,
        Accept sample ∧ ShiftedGood sample →
          (Accept sample ∧ OriginalGood sample) ∨
            (Accept sample ∧ ShiftedGood sample ∧ ¬ OriginalGood sample) := by
    intro sample hsample
    by_cases hOrig : OriginalGood sample
    · exact Or.inl ⟨hsample.1, hOrig⟩
    · exact Or.inr ⟨hsample.1, hsample.2, hOrig⟩
  have hge :=
    eventProb_ge_sub_of_event_imp_or
      (Ω := PlowDimPlanePointSample K F m)
      (Ideal := fun sample => Accept sample ∧ ShiftedGood sample)
      (Actual := fun sample => Accept sample ∧ OriginalGood sample)
      (Bad := fun sample => Accept sample ∧ ShiftedGood sample ∧ ¬ OriginalGood sample)
      hcover
  linarith

omit [Fintype Fˣ] in
/--
Fixed-`u` coverage: if the summed accepted-explained mass of `Good` is at least `γ - loss`, the
probability that a sample is rejected at `u` or explained by `Good` is at least
`1 - (consistency - γ + loss + |Good.offDiag| * (m*d0)/|F| + degenerate loss)`.
-/
theorem eventProb_pointwiseReject_or_originalGood_ge
    (hm : 0 < m)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (Good : Finset (MvPolynomial (Fin m) F)) (u : Fin 2 → F)
    {γ loss : ℝ}
    (hdegree_lt_one :
      (((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) < 1)
    (hdegree :
      ∀ P : MvPolynomial (Fin m) F, P ∈ Good → P.totalDegree ≤ m * d0)
    (hsum :
      γ - loss ≤
        ∑ P ∈ Good,
          (plowDimLemma9FixedCorePatchedSurface
            (K := K) (F := F) (m := m) (d0 := d0) B A c).acceptExplainedMass P) :
    1 -
        ((plowDimLemma9FixedCorePatchedSurface
            (K := K) (F := F) (m := m) (d0 := d0) B A c).consistency - γ +
          loss +
          (Good.offDiag.card : ℝ) *
            (((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) +
          plowDimSection6FixedCoreDegenerateLoss K F m) ≤
      eventProb (fun sample : PlowDimPlanePointSample K F m =>
        ¬ plowDimFixedCorePointwiseAccept
            (K := K) (F := F) (m := m) (d0 := d0) B A c sample u ∨
          ListSoundness.goodIndexedEvent Good
            (plowDimPlanePointFixedCoreExplains
              (K := K) (F := F) (m := m) (d0 := d0) B A c)
            sample) := by
  classical
  let Accept : PlowDimPlanePointSample K F m → Prop := fun sample =>
    plowDimFixedCorePointwiseAccept
      (K := K) (F := F) (m := m) (d0 := d0) B A c sample u
  let OriginalGood : PlowDimPlanePointSample K F m → Prop := fun sample =>
    ListSoundness.goodIndexedEvent Good
      (plowDimPlanePointFixedCoreExplains
        (K := K) (F := F) (m := m) (d0 := d0) B A c)
      sample
  let surface :=
    plowDimLemma9FixedCorePatchedSurface
      (K := K) (F := F) (m := m) (d0 := d0) B A c
  let pairBudget : ℝ :=
    (Good.offDiag.card : ℝ) * (((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ))
  let degLoss : ℝ := plowDimSection6FixedCoreDegenerateLoss K F m
  have hAccept :
      eventProb Accept = surface.consistency := by
    dsimp [Accept, surface]
    exact eventProb_plowDimFixedCorePointwiseAccept_eq_consistency
      (K := K) (F := F) (m := m) (d0 := d0) B A c u
  have hOriginal :
      γ - loss - pairBudget - degLoss ≤
        eventProb (fun sample : PlowDimPlanePointSample K F m =>
          Accept sample ∧ OriginalGood sample) := by
    dsimp [Accept, OriginalGood, pairBudget, degLoss]
    exact
      eventProb_pointwiseAccept_and_originalGood_ge
        (K := K) (F := F) (m := m) (d0 := d0)
        hm B A c Good u hdegree_lt_one hdegree hsum
  have hGood :
      surface.consistency -
          (surface.consistency - γ + loss + pairBudget + degLoss) ≤
        eventProb (fun sample : PlowDimPlanePointSample K F m =>
          Accept sample ∧ OriginalGood sample) := by
    linarith
  change
    1 - (surface.consistency - γ + loss + pairBudget + degLoss) ≤
      eventProb (fun sample : PlowDimPlanePointSample K F m =>
        ¬ Accept sample ∨ OriginalGood sample)
  exact
    eventProb_not_accept_or_good_ge_of_accept_sub_le
      (Ω := PlowDimPlanePointSample K F m)
      Accept OriginalGood hAccept hGood

omit [Fintype Fˣ] in
/--
The pointwise full-coverage hypothesis `plowDimFixedCorePointwiseFullCoverage` at slack `delta`
holds when `m * d0 < |F|` and, for every list of at most `2/θ` candidates, `delta` is at least the
Claim 1-to-Claim 2 residual loss plus `|Good.offDiag| * (m*d0)/|F|` plus the Section 6 degenerate
loss.  The proof averages the fixed-`u` bound `eventProb_pointwiseReject_or_originalGood_ge` over
`u`.
-/
theorem plowDimFixedCorePointwiseFullCoverage_of_pointwiseReject_or_originalGood
    (hm : 0 < m)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    {delta : ℝ}
    (hdegree_lt_one :
      (((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) < 1)
    (hdelta :
      ∀ Good : Finset (MvPolynomial (Fin m) F),
        (Good.card : ℝ) ≤ 2 / mrLemma9DimensionTheta K F m d0 →
          mrLemma9Claim1ToClaim2ResidualLoss K F m d0 +
                (Good.offDiag.card : ℝ) *
                  (((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) +
              plowDimSection6FixedCoreDegenerateLoss K F m ≤ delta) :
    plowDimFixedCorePointwiseFullCoverage
      (K := K) (F := F) (m := m) (d0 := d0) B A c delta := by
  classical
  intro Good γ _hγ_pos _hγ_le _htarget_pos hcard hdegree hsum
  let surface :=
    plowDimLemma9FixedCorePatchedSurface
      (K := K) (F := F) (m := m) (d0 := d0) B A c
  let residualLoss := mrLemma9Claim1ToClaim2ResidualLoss K F m d0
  let pairBudget : ℝ :=
    (Good.offDiag.card : ℝ) * (((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ))
  let degLoss : ℝ := plowDimSection6FixedCoreDegenerateLoss K F m
  let Coverage : PlowDimPlanePointSample K F m → (Fin 2 → F) → Prop :=
    fun sample u =>
      ¬ plowDimFixedCorePointwiseAccept
          (K := K) (F := F) (m := m) (d0 := d0) B A c sample u ∨
        ListSoundness.goodIndexedEvent Good
          (plowDimPlanePointFixedCoreExplains
            (K := K) (F := F) (m := m) (d0 := d0) B A c)
          sample
  have hfixed :
      ∀ u : Fin 2 → F,
        1 - (surface.consistency - γ + residualLoss + pairBudget + degLoss) ≤
          eventProb (fun sample : PlowDimPlanePointSample K F m => Coverage sample u) := by
    intro u
    dsimp [Coverage, surface, residualLoss, pairBudget, degLoss]
    exact
      eventProb_pointwiseReject_or_originalGood_ge
        (K := K) (F := F) (m := m) (d0 := d0)
        hm B A c Good u hdegree_lt_one hdegree
        (by simpa [residualLoss, mrLemma9Claim1ToClaim2ResidualLoss] using hsum)
  have hconst_avg :
      Probability.avg (fun _u : Fin 2 → F =>
          1 - (surface.consistency - γ + residualLoss + pairBudget + degLoss)) =
        1 - (surface.consistency - γ + residualLoss + pairBudget + degLoss) := by
    have hcard : (Fintype.card (Fin 2 → F) : ℝ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    unfold Probability.avg
    rw [Finset.sum_const, nsmul_eq_mul]
    field_simp [hcard]
    simp [Finset.card_univ]
    ring_nf
  have havg_u :
      1 - (surface.consistency - γ + residualLoss + pairBudget + degLoss) ≤
        Probability.avg (fun u : Fin 2 → F =>
          eventProb (fun sample : PlowDimPlanePointSample K F m => Coverage sample u)) := by
    rw [← hconst_avg]
    exact Probability.avg_le_avg' hfixed
  have hswap :
      Probability.avg (fun u : Fin 2 → F =>
          eventProb (fun sample : PlowDimPlanePointSample K F m => Coverage sample u)) =
        Probability.avg (fun sample : PlowDimPlanePointSample K F m =>
          eventProb (fun u : Fin 2 → F => Coverage sample u)) := by
    let ProductCoverage : PlowDimPlanePointSample K F m × (Fin 2 → F) → Prop :=
      fun sample => Coverage sample.1 sample.2
    calc
      Probability.avg (fun u : Fin 2 → F =>
          eventProb (fun sample : PlowDimPlanePointSample K F m => Coverage sample u))
          = eventProb ProductCoverage := by
            rw [eventProb_prod_eq_avg_left]
      _ = Probability.avg (fun sample : PlowDimPlanePointSample K F m =>
            eventProb (fun u : Fin 2 → F => Coverage sample u)) := by
            rw [eventProb_prod_eq_avg_right]
  have hsmall :
      residualLoss + pairBudget + degLoss ≤ delta := by
    dsimp [residualLoss, pairBudget, degLoss]
    exact hdelta Good hcard
  have hlower :
      1 - (surface.consistency - γ + delta) ≤
        1 - (surface.consistency - γ + residualLoss + pairBudget + degLoss) := by
    linarith
  exact hlower.trans (havg_u.trans_eq hswap)

end

end
end PCP.MRLowDegree
