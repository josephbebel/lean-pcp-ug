import PCP.ABSSW.ZeroGrid

/-!
# Soundness of the zero-grid test (Theorem 6.1 of TR26-134)

Theorem 6.1 of Amireddy–Behera–Srinivasan–Sudan–Willumsgaard, *A simple algebraic proof of the
PCP theorem* (ECCC TR26-134): if the zero-grid test ZERO (Algorithm 7) rejects with small
probability and the received tables are close to Hadamard encodings of polynomials `P` and `M`
of bounded degree, then `P` vanishes on the grid `H^m`. The proof combines the two union bounds
of Appendix D with two applications of the Schwartz–Zippel lemma and the certificate implication
`zeroGrid_certificate_vanishes_on_grid`.
-/

namespace PCP.ABSSW
section

noncomputable section

open scoped BigOperators

variable {F : Type*} [Field F]

/-- The degree-one proximity event for the certificate table: at the sampled point, `pi`
differs from the Hadamard encoding of `M` on the sampled degree-one query (lifted to degree
`r`). Theorem 6.1 assumes it has probability `≤ δ`. -/
def zeroGridCertificateDegreeOneMismatch {m t r : ℕ} [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r)
    (pi : (Fin (m + m) → F) → DegreeHadamardQuery t r → ZMod 2)
    (M : MvPolynomial (Fin (m + m)) F)
    (p : (Fin (m + m) → F) × DegreeHadamardQuery t 1) : Prop :=
  pi p.1 (degreeHadamardQueryLift hr p.2) ≠
    degreeHadamardEncode (basis.repr (MvPolynomial.eval p.1 M))
      (degreeHadamardQueryLift hr p.2)

/-- The degree-one proximity event for the received table: at the sampled point, `f` differs
from the Hadamard encoding of `P` on the sampled degree-one query (lifted to degree `r`).
Theorem 6.1 assumes it has probability `≤ δ`. -/
def zeroGridReceivedDegreeOneMismatch {m t r : ℕ} [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (P : MvPolynomial (Fin m) F)
    (p : (Fin m → F) × DegreeHadamardQuery t 1) : Prop :=
  f p.1 (degreeHadamardQueryLift hr p.2) ≠
    degreeHadamardEncode (basis.repr (MvPolynomial.eval p.1 P))
      (degreeHadamardQueryLift hr p.2)

/-- The map `a ↦ Z_H(a)` obtained by evaluating the vanishing polynomials of Corollary 2.10;
it is the graph map of Algorithm 7. -/
def zeroGridVanishingEvaluationMap {m : ℕ} (H : Finset F) :
    (Fin m → F) → Fin m → F :=
  fun x i => MvPolynomial.eval x (zeroGridVanishingMap H i)

/-- **Theorem 6.1 of TR26-134 (soundness of ZERO), finite-field form.** Assume the hypotheses
of Theorem 5.1: `F` has characteristic 2, `c` is even with `2 ≤ c ≤ m1`, `ζ` is a primitive
`(c+1)`-th root of unity, `100000(c+1)³ ≤ |F|` and `(m1-1)^c ≤ d`. Suppose `pi` and `f` are
`δ`-close on degree-one queries to the Hadamard encodings of a certificate `M` of total degree
`≤ 4cd` and of `P` of total degree `≤ dP`, and Algorithm 7 rejects with probability `≤ η`. Let
`B = newLCFixedPointFailureBound c (4cd) η (2δ)` be the failure bound of Theorem 5.1. If
`2(η + B) < 1 - 4cd/|F|` and `2(η + B + 2δ) < 1 - max(4cd, dP)·|H|/|F|` (Appendix D's final
inequalities), then `P` vanishes at every point of `H^m`.

The two inequalities make `Pr_a[M(a,0) ≠ 0]` and `Pr_a[M(a,Z_H(a)) ≠ P(a)]` smaller than the
Schwartz–Zippel thresholds, so `M(X,0) = 0` and `M(X,Z_H(X)) = P(X)`. -/
theorem zeroGrid_theorem61_soundness
    {m m1 c d dP t r : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    [CharP F 2] (hcEven : Even c) {zeta : F}
    (hzeta : IsPrimitiveRoot zeta (c + 1))
    (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r)
    (H : Finset F) (hH : 1 ≤ H.card)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (pi : (Fin (m + m) → F) → DegreeHadamardQuery t r → ZMod 2)
    (piLines : ((Fin (m + m) → F) × (Fin (m + m) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (hc : 2 ≤ c) (hcm : c ≤ m1) (hd : (m1 - 1) ^ c ≤ d)
    (P : MvPolynomial (Fin m) F) (hP : P.totalDegree ≤ dP)
    (M : MvPolynomial (Fin (m + m)) F) (hM : M.totalDegree ≤ 4 * c * d)
    (delta eta : ℝ) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    letI : Fintype (WeightedNewLCTestSample (F := F) (m + m) m1 c t r) :=
      weightedNewLCTestSampleFintype (m + m) m1 c t r
    letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
    letI : Fintype (zeroGridSample (F := F) m m1 c t r) := by
      dsimp [zeroGridSample]
      infer_instance
    Probability.eventProb (zeroGridCertificateDegreeOneMismatch basis hr pi M) ≤ delta →
    Probability.eventProb (zeroGridReceivedDegreeOneMismatch basis hr f P) ≤ delta →
    Probability.eventProb (zeroGridRejectEvent
      (zeroGridVanishingEvaluationMap H)
      basis zeta hr f pi piLines) ≤ eta →
    2 * (eta + newLCFixedPointFailureBound (F := F) c (4 * c * d) eta
      (2 * delta)) < 1 - (4 * c * d : ℝ) / (Fintype.card F : ℝ) →
    2 * (eta + newLCFixedPointFailureBound (F := F) c (4 * c * d) eta
      (2 * delta) + 2 * delta) <
        1 - ((max (4 * c * d) dP * H.card : ℕ) : ℝ) / (Fintype.card F : ℝ) →
    ∀ a : Fin m → F, (∀ i, a i ∈ H) → MvPolynomial.eval a P = 0 := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : Fintype (WeightedNewLCTestSample (F := F) (m + m) m1 c t r) :=
    weightedNewLCTestSampleFintype (m + m) m1 c t r
  let _ : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  let _ : Fintype (zeroGridSample (F := F) m m1 c t r) := by
    dsimp [zeroGridSample]
    infer_instance
  intro hpiM hfP hrejection horiginThreshold hgraphThreshold
  change Probability.eventProb (fun p : (Fin (m + m) → F) × DegreeHadamardQuery t 1 =>
    pi p.1 (degreeHadamardQueryLift hr p.2) ≠
      degreeHadamardEncode (basis.repr (MvPolynomial.eval p.1 M))
        (degreeHadamardQueryLift hr p.2)) ≤ delta at hpiM
  change Probability.eventProb (fun p : (Fin m → F) × DegreeHadamardQuery t 1 =>
    f p.1 (degreeHadamardQueryLift hr p.2) ≠
      degreeHadamardEncode (basis.repr (MvPolynomial.eval p.1 P))
        (degreeHadamardQueryLift hr p.2)) ≤ delta at hfP
  have hRejectZ : Probability.eventProb (zeroGridRejectEvent (zeroGridVanishingEvaluationMap H)
      basis zeta hr f pi piLines) ≤ eta := hrejection
  have hOriginFailure :
      Probability.eventProb (zeroGridOriginFailure basis zeta hr pi piLines) ≤
        Probability.eventProb (zeroGridRejectEvent (zeroGridVanishingEvaluationMap H)
          basis zeta hr f pi piLines) := by
    apply Probability.eventProb_mono
    intro x hx
    rw [zeroGridRejectEvent_iff]
    exact Or.inl hx
  have hGraphFailure :
      Probability.eventProb (zeroGridGraphFailure (zeroGridVanishingEvaluationMap H)
        basis zeta hr f pi piLines) ≤
        Probability.eventProb (zeroGridRejectEvent (zeroGridVanishingEvaluationMap H)
          basis zeta hr f pi piLines) := by
    apply Probability.eventProb_mono
    intro x hx
    rw [zeroGridRejectEvent_iff]
    exact Or.inr hx
  let Rorigin : (Fin m → F) → ℝ := fun a =>
    Probability.avg (fun L : HomogeneousHadamardQuery t =>
      Probability.eventProb (weightedNewLCReject (c := c) basis zeta hr pi piLines
        (zeroGridOrigin a) L))
  let Rgraph : (Fin m → F) → ℝ := fun a =>
    Probability.avg (fun L : HomogeneousHadamardQuery t =>
      Probability.eventProb (weightedNewLCReject (c := c) basis zeta hr pi piLines
        (zeroGridGraphPoint (zeroGridVanishingEvaluationMap H) a) L))
  have hlocalOrigin :
      Probability.eventProb (fun x : zeroGridSample (F := F) m m1 c t r =>
        zeroGridNewLCFailureAgainst basis zeta hr pi piLines M
          (zeroGridOrigin x.1) x) ≤
        newLCFixedPointFailureBound (F := F) c (4 * c * d) eta (2 * delta) := by
    calc
      Probability.eventProb (fun x : zeroGridSample (F := F) m m1 c t r =>
          zeroGridNewLCFailureAgainst basis zeta hr pi piLines M
            (zeroGridOrigin x.1) x) ≤
          Probability.avg (fun a : Fin m → F =>
            newLCFixedPointFailureBound (F := F) c (4 * c * d) (Rorigin a)
              (2 * delta)) := by
        simpa only [Rorigin] using
          (zeroGridNewLCFailureAgainst_eventProb_le_avg_theorem51 hcEven hzeta
            hroom hfield basis hr pi piLines hc hcm hd M hM delta zeroGridOrigin
            hpiM)
      _ ≤ newLCFixedPointFailureBound (F := F) c (4 * c * d) eta (2 * delta) := by
        apply avg_newLCFixedPointFailureBound_le_of_avg_le
        calc
          Probability.avg Rorigin ≤
              Probability.eventProb (zeroGridRejectEvent (zeroGridVanishingEvaluationMap H)
                basis zeta hr f pi piLines) := by
            change Probability.avg (fun a : Fin m → F =>
              Probability.avg (fun L : HomogeneousHadamardQuery t =>
                Probability.eventProb (weightedNewLCReject (c := c) basis zeta hr pi piLines
                  (zeroGridOrigin a) L))) ≤ _
            calc
              _ = Probability.eventProb (fun x : zeroGridSample (F := F) m m1 c t r =>
                  weightedNewLCReject (c := c) basis zeta hr pi piLines
                    (zeroGridOrigin x.1) x.2.1 x.2.2) := by
                symm
                exact zeroGridNewLCReject_eventProb_eq_avg_of_fintype hroom
                  inferInstance inferInstance basis zeta hr pi piLines zeroGridOrigin
              _ ≤ Probability.eventProb (zeroGridRejectEvent (zeroGridVanishingEvaluationMap H)
                  basis zeta hr f pi piLines) := by
                apply Probability.eventProb_mono
                intro x hx
                rw [zeroGridRejectEvent_iff]
                exact Or.inl (Or.inl hx)
          _ ≤ eta := hRejectZ
  have hlocalGraph :
      Probability.eventProb (fun x : zeroGridSample (F := F) m m1 c t r =>
        zeroGridNewLCFailureAgainst basis zeta hr pi piLines M
          (zeroGridGraphPoint (zeroGridVanishingEvaluationMap H) x.1) x) ≤
        newLCFixedPointFailureBound (F := F) c (4 * c * d) eta (2 * delta) := by
    calc
      Probability.eventProb (fun x : zeroGridSample (F := F) m m1 c t r =>
          zeroGridNewLCFailureAgainst basis zeta hr pi piLines M
            (zeroGridGraphPoint (zeroGridVanishingEvaluationMap H) x.1) x) ≤
          Probability.avg (fun a : Fin m → F =>
            newLCFixedPointFailureBound (F := F) c (4 * c * d) (Rgraph a)
              (2 * delta)) := by
        simpa only [Rgraph] using
          (zeroGridNewLCFailureAgainst_eventProb_le_avg_theorem51 hcEven hzeta
            hroom hfield basis hr pi piLines hc hcm hd M hM delta
            (zeroGridGraphPoint (zeroGridVanishingEvaluationMap H))
            hpiM)
      _ ≤ newLCFixedPointFailureBound (F := F) c (4 * c * d) eta (2 * delta) := by
        apply avg_newLCFixedPointFailureBound_le_of_avg_le
        calc
          Probability.avg Rgraph ≤
              Probability.eventProb (zeroGridRejectEvent (zeroGridVanishingEvaluationMap H)
                basis zeta hr f pi piLines) := by
            change Probability.avg (fun a : Fin m → F =>
              Probability.avg (fun L : HomogeneousHadamardQuery t =>
                Probability.eventProb (weightedNewLCReject (c := c) basis zeta hr pi piLines
                  (zeroGridGraphPoint (zeroGridVanishingEvaluationMap H) a) L))) ≤ _
            calc
              _ = Probability.eventProb (fun x : zeroGridSample (F := F) m m1 c t r =>
                  weightedNewLCReject (c := c) basis zeta hr pi piLines
                    (zeroGridGraphPoint (zeroGridVanishingEvaluationMap H) x.1)
                      x.2.1 x.2.2) := by
                symm
                exact zeroGridNewLCReject_eventProb_eq_avg_of_fintype hroom
                  inferInstance inferInstance basis zeta hr pi piLines
                  (zeroGridGraphPoint (zeroGridVanishingEvaluationMap H))
              _ ≤ Probability.eventProb (zeroGridRejectEvent (zeroGridVanishingEvaluationMap H)
                  basis zeta hr f pi piLines) := by
                apply Probability.eventProb_mono
                intro x hx
                rw [zeroGridRejectEvent_iff]
                exact Or.inr (Or.inl hx)
          _ ≤ eta := hRejectZ
  have horiginEncoded :
      Probability.eventProb (zeroGridOriginEncodedNonzero (m1 := m1) (c := c) basis hr M) ≤
        eta + newLCFixedPointFailureBound (F := F) c (4 * c * d) eta (2 * delta) := by
    calc
      Probability.eventProb (zeroGridOriginEncodedNonzero (m1 := m1) (c := c) basis hr M) ≤
          Probability.eventProb (zeroGridOriginFailure basis zeta hr pi piLines) +
            Probability.eventProb (fun x : zeroGridSample (F := F) m m1 c t r =>
              zeroGridNewLCFailureAgainst basis zeta hr pi piLines M
              (zeroGridOrigin x.1) x) :=
        zeroGridOriginEncodedNonzero_eventProb_le_of_fintype inferInstance
          basis zeta hr pi piLines M
      _ ≤ eta + newLCFixedPointFailureBound (F := F) c (4 * c * d) eta (2 * delta) :=
        add_le_add
          (hOriginFailure.trans hrejection)
          hlocalOrigin
  have hreceived :
      Probability.eventProb (zeroGridReceivedMismatch (m1 := m1) (c := c) basis hr f P) ≤
        2 * delta :=
    (zeroGridReceivedMismatch_eventProb_le_two_mul_degreeOne hroom basis hr f P).trans
      (mul_le_mul_of_nonneg_left hfP (by norm_num))
  have hgraphEncoded :
      Probability.eventProb (zeroGridGraphEncodedMismatch (m1 := m1) (c := c)
        (zeroGridVanishingEvaluationMap H) basis hr M P) ≤
        eta + newLCFixedPointFailureBound (F := F) c (4 * c * d) eta (2 * delta) +
          2 * delta := by
    calc
      Probability.eventProb (zeroGridGraphEncodedMismatch (m1 := m1) (c := c)
          (zeroGridVanishingEvaluationMap H) basis hr M P) ≤
          Probability.eventProb (zeroGridGraphFailure (zeroGridVanishingEvaluationMap H)
            basis zeta hr f pi piLines) +
            Probability.eventProb (fun x : zeroGridSample (F := F) m m1 c t r =>
              zeroGridNewLCFailureAgainst basis zeta hr pi piLines M
                (zeroGridGraphPoint (zeroGridVanishingEvaluationMap H) x.1) x) +
              Probability.eventProb (zeroGridReceivedMismatch (m1 := m1) (c := c) basis hr f P) :=
        zeroGridGraphEncodedMismatch_eventProb_le_of_fintype inferInstance
          (zeroGridVanishingEvaluationMap H) basis zeta hr f pi piLines M P
      _ ≤ eta + newLCFixedPointFailureBound (F := F) c (4 * c * d) eta (2 * delta) +
          2 * delta := by
        exact add_le_add (add_le_add (hGraphFailure.trans hrejection) hlocalGraph)
          hreceived
  have horiginScalar : Probability.eventProb (fun a : Fin m → F =>
      MvPolynomial.eval (zeroGridOrigin a) M ≠ 0) ≤
      2 * (eta + newLCFixedPointFailureBound (F := F) c (4 * c * d) eta
        (2 * delta)) := by
    rw [zeroGridOriginEncodedNonzero_eventProb_eq_half_scalar hroom basis hr M] at horiginEncoded
    nlinarith [horiginEncoded]
  have hgraphScalar : Probability.eventProb (fun a : Fin m → F =>
      MvPolynomial.eval (zeroGridGraphPoint (zeroGridVanishingEvaluationMap H) a) M ≠
        MvPolynomial.eval a P) ≤
      2 * (eta + newLCFixedPointFailureBound (F := F) c (4 * c * d) eta
        (2 * delta) + 2 * delta) := by
    rw [zeroGridGraphEncodedMismatch_eventProb_eq_half_scalar hroom
      (zeroGridVanishingEvaluationMap H) basis hr M P] at hgraphEncoded
    nlinarith [hgraphEncoded]
  have hOriginPoly : zeroGridOriginSubstitute M = 0 := by
    apply mvPolynomial_eq_zero_of_eventProb_ne_zero_lt_one_sub_degree_div_card
      (zeroGridOriginSubstitute M)
      ((zeroGridOriginSubstitute_totalDegree_le M).trans hM)
    simpa [zeroGridOriginSubstitute_eval, Nat.cast_mul] using
      (lt_of_le_of_lt horiginScalar horiginThreshold)
  have hGraphPoly : zeroGridGraphDifference H M P = 0 := by
    apply mvPolynomial_eq_zero_of_eventProb_ne_zero_lt_one_sub_degree_div_card
      (zeroGridGraphDifference H M P)
      (zeroGridGraphDifference_totalDegree_le H hH M P
        (hM.trans (Nat.le_max_left _ _)) (hP.trans (Nat.le_max_right _ _)))
    have hgraphScalarForm : Probability.eventProb (fun a : Fin m → F =>
        MvPolynomial.eval (zeroGridGraphPoint (fun x i =>
          MvPolynomial.eval x (zeroGridVanishingMap H i)) a) M ≠
          MvPolynomial.eval a P) ≤
        2 * (eta + newLCFixedPointFailureBound (F := F) c (4 * c * d) eta
          (2 * delta) + 2 * delta) := by
      rw [← show zeroGridVanishingEvaluationMap H = (fun x i =>
        MvPolynomial.eval x (zeroGridVanishingMap H i)) by rfl]
      exact hgraphScalar
    simpa [zeroGridGraphDifference_eval, zeroGridVanishingEvaluationMap,
      sub_ne_zero, Nat.cast_mul] using
      (lt_of_le_of_lt hgraphScalarForm hgraphThreshold)
  apply zeroGrid_certificate_vanishes_on_grid H P M
  · intro a
    rw [← zeroGridOriginSubstitute_eval, hOriginPoly]
    rfl
  · intro a
    apply sub_eq_zero.mp
    have hEval := congrArg (MvPolynomial.eval a) hGraphPoly
    simpa [zeroGridGraphDifference_eval, zeroGridVanishingEvaluationMap] using hEval

end

end
end PCP.ABSSW
