import PCP.ABSSW.LDT.Warmup

/-!
# Soundness of the corrected local corrector (Algorithm 6, NewLC)

This file formalizes Appendix C of Amireddy–Behera–Srinivasan–Sudan–Willumsgaard,
*A simple algebraic proof of the PCP theorem* (ECCC TR26-134): the soundness analysis of the
local corrector NewLC (Algorithm 6) with the barycentric syntax test of the corrected verifier, at
a fixed base point `a`. Its rejection event `weightedNewLCReject` has three parts: the Hadamard
test on a line table, the barycentric syntax test, and the comparison of the local correction
with the received word. Writing `R` for the rejection probability averaged over the output
query `L`, the main result is Claim C.1 (`newLC_claimC1_receivedLocalCorrection_avg_le`): the
local correction of the received line tables agrees with the Hadamard encoding of the selected
line polynomial except with probability bounded by an explicit multiple of `R`. The verifier
and the shared Algorithm 5 machinery are in `PCP.ABSSW.LDT.Warmup`.
-/

namespace PCP.ABSSW
section

noncomputable section

variable {F : Type*} [Field F]

/-- The decoded-field step of Lemma 4.3 at a fixed base point `a`: half the rejection probability
of the weighted field test on the decoded line table `newLDTLineCorrection` is at most the
rejection probability of the binary syntax test on the received line tables plus `c + 2` times
the disagreement between the received tables and the encoding of their decoding. -/
theorem weightedNewLC_lineCorrection_weightedFieldReject_half_avg_le
    {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F]
    (hroom : c + 1 < Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (a : Fin m → F) :
    (1 / 2 : ℝ) * Probability.avg (fun b : Fin m → F =>
      Probability.eventProb (fun p : ((Fin c × Fin m1 → F) × (Fin c × Fin m1 → F)) ×
        (Fin (c + 2) ↪ F) =>
        weightedLowDegreeTestValue p.2 (newLDTLineCorrection basis g (a, b))
          p.1.1 p.1.2 ≠ 0)) ≤
      Probability.avg (fun b : Fin m → F =>
        Probability.eventProb (fun p : (((Fin c × Fin m1 → F) × (Fin c × Fin m1 → F)) ×
          (Fin (c + 2) ↪ F)) × HomogeneousHadamardQuery t =>
          weightedLowDegreeBinaryTestValue basis hr p.1.2 (fun w => g (a, b) w)
            p.1.1.1 p.1.1.2 p.2 ≠ 0)) +
        (c + 2 : ℝ) * Probability.avg (fun b : Fin m → F =>
          Probability.eventProb (fun p : (Fin c × Fin m1 → F) × HomogeneousHadamardQuery t =>
            g (a, b) p.1 (homogeneousHadamardDegreeQuery hr p.2) ≠
              degreeHadamardEncode
                (basis.repr (newLDTLineCorrection basis g (a, b) p.1))
                (homogeneousHadamardDegreeQuery hr p.2))) := by
  have hcard : c + 2 ≤ Fintype.card F := by omega
  let alpha0 : Fin (c + 2) ↪ F :=
    (Fin.castLEEmb hcard).trans (Fintype.equivFin F).symm.toEmbedding
  let : Nonempty (Fin (c + 2) ↪ F) := ⟨alpha0⟩
  let : Nonempty (HomogeneousHadamardQuery t) := ⟨0⟩
  calc
    (1 / 2 : ℝ) * Probability.avg (fun b : Fin m → F =>
        Probability.eventProb (fun p : ((Fin c × Fin m1 → F) × (Fin c × Fin m1 → F)) ×
          (Fin (c + 2) ↪ F) =>
          weightedLowDegreeTestValue p.2 (newLDTLineCorrection basis g (a, b))
            p.1.1 p.1.2 ≠ 0)) ≤
        Probability.avg (fun b : Fin m → F =>
          Probability.eventProb (fun p : (((Fin c × Fin m1 → F) × (Fin c × Fin m1 → F)) ×
            (Fin (c + 2) ↪ F)) × HomogeneousHadamardQuery t =>
            weightedLowDegreeBinaryTestValue basis hr p.1.2 (fun w => g (a, b) w)
              p.1.1.1 p.1.1.2 p.2 ≠ 0) +
            (c + 2 : ℝ) * Probability.eventProb
              (fun p : (Fin c × Fin m1 → F) × HomogeneousHadamardQuery t =>
                g (a, b) p.1 (homogeneousHadamardDegreeQuery hr p.2) ≠
                  degreeHadamardEncode
                    (basis.repr (newLDTLineCorrection basis g (a, b) p.1))
                    (homogeneousHadamardDegreeQuery hr p.2))) := by
      rw [← Probability.avg_mul_left]
      apply Probability.avg_le_avg
      intro b
      exact weightedLowDegreeFieldReject_half_le_binaryAdd_lineError_eventProb
        (ι := Fin c × Fin m1) (c := c) basis hr
          (fun w => g (a, b) w) (newLDTLineCorrection basis g (a, b))
    _ = Probability.avg (fun b : Fin m → F =>
          Probability.eventProb (fun p : (((Fin c × Fin m1 → F) × (Fin c × Fin m1 → F)) ×
            (Fin (c + 2) ↪ F)) × HomogeneousHadamardQuery t =>
            weightedLowDegreeBinaryTestValue basis hr p.1.2 (fun w => g (a, b) w)
              p.1.1.1 p.1.1.2 p.2 ≠ 0)) +
        (c + 2 : ℝ) * Probability.avg (fun b : Fin m → F =>
          Probability.eventProb (fun p : (Fin c × Fin m1 → F) × HomogeneousHadamardQuery t =>
            g (a, b) p.1 (homogeneousHadamardDegreeQuery hr p.2) ≠
              degreeHadamardEncode
                (basis.repr (newLDTLineCorrection basis g (a, b) p.1))
                (homogeneousHadamardDegreeQuery hr p.2))) := by
      rw [Probability.avg_add, Probability.avg_mul_left]

/-- Claim 4.6 at a fixed base point `a`: the disagreement between the received line tables and
the Hadamard encoding of their decoding, averaged over the line direction `b` and the table
address `w`, is at most `2(3h + P)`, where `h` is the averaged Hadamard-test rejection
probability and `P` the probability that it is at least `1/20`. Only `b` and `w` are averaged,
unlike the global Algorithm 5 statement. -/
theorem newLC_lineCorrection_homogeneousDisagreement_avg_le
    {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (a : Fin m → F) :
    Probability.avg (fun bw : (Fin m → F) × (Fin c × Fin m1 → F) =>
      Probability.eventProb (fun L : HomogeneousHadamardQuery t =>
        g (a, bw.1) bw.2 (homogeneousHadamardDegreeQuery hr L) ≠
          degreeHadamardEncode
            (basis.repr (newLDTLineCorrection basis g (a, bw.1) bw.2))
            (homogeneousHadamardDegreeQuery hr L))) ≤
      2 * (3 * Probability.avg (newLDTBaseHadRejectProb hr
        (fun bw : (Fin m → F) × (Fin c × Fin m1 → F) =>
          g (a, bw.1) bw.2)) +
        Probability.eventProb (fun bw : (Fin m → F) × (Fin c × Fin m1 → F) =>
          (1 / 20 : ℝ) ≤ newLDTBaseHadRejectProb hr
            (fun bw => g (a, bw.1) bw.2) bw)) := by
  let h : (Fin m → F) × (Fin c × Fin m1 → F) →
      DegreeHadamardQuery t r → ZMod 2 := fun bw => g (a, bw.1) bw.2
  let _ : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
  let _ : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  calc
    Probability.avg (fun bw : (Fin m → F) × (Fin c × Fin m1 → F) =>
        Probability.eventProb (fun L : HomogeneousHadamardQuery t =>
          g (a, bw.1) bw.2 (homogeneousHadamardDegreeQuery hr L) ≠
            degreeHadamardEncode
              (basis.repr (newLDTLineCorrection basis g (a, bw.1) bw.2))
              (homogeneousHadamardDegreeQuery hr L))) =
        Probability.avg (fun bw => Probability.eventProb (fun L : HomogeneousHadamardQuery t =>
          h bw (homogeneousHadamardDegreeQuery hr L) ≠
            degreeHadamardEncode (basis.repr (newLDTBaseCorrection basis h bw))
              (homogeneousHadamardDegreeQuery hr L))) := by
      rfl
    _ ≤ Probability.avg (fun bw => 2 * Probability.eventProb (fun Q : DegreeHadamardQuery t 1 =>
          h bw (degreeHadamardQueryLift hr Q) ≠
            degreeHadamardEncode (basis.repr (newLDTBaseCorrection basis h bw))
              (degreeHadamardQueryLift hr Q))) := by
      apply Probability.avg_le_avg
      intro bw
      exact homogeneousHadamardDegreeQueryLift_eventProb_le_two_mul hr
        (fun Q => h bw Q ≠
          degreeHadamardEncode (basis.repr (newLDTBaseCorrection basis h bw)) Q)
    _ = 2 * Probability.avg (fun bw => Probability.eventProb (fun Q : DegreeHadamardQuery t 1 =>
          h bw (degreeHadamardQueryLift hr Q) ≠
            degreeHadamardEncode (basis.repr (newLDTBaseCorrection basis h bw))
              (degreeHadamardQueryLift hr Q))) := by
      rw [Probability.avg_mul_left]
    _ ≤ 2 * (3 * Probability.avg (newLDTBaseHadRejectProb hr h) +
          Probability.eventProb (fun bw =>
            (1 / 20 : ℝ) ≤ newLDTBaseHadRejectProb hr h bw)) := by
      exact mul_le_mul_of_nonneg_left
        (newLDTBaseCorrection_degreeOne_avg_le_three_mul_avg_reject_add_bad
          basis hr h) (by norm_num)

/-- The Hadamard-test rejection probability of the line tables, averaged over `(b, w)`, is at most
the NewLC rejection probability averaged over the output query `L` (the first part of
`weightedNewLCReject` does not depend on `L`). -/
theorem newLC_lineHadRejectProb_avg_le_reject_avg
    {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F]
    (hroom : c + 1 < Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F) (hr : 1 ≤ r)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (a : Fin m → F) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    letI : Fintype (WeightedNewLCTestSample (F := F) m m1 c t r) :=
      weightedNewLCTestSampleFintype m m1 c t r
    Probability.avg (newLDTBaseHadRejectProb hr
      (fun bw : (Fin m → F) × (Fin c × Fin m1 → F) =>
        g (a, bw.1) bw.2)) ≤
      Probability.avg (fun L : HomogeneousHadamardQuery t =>
        Probability.eventProb (weightedNewLCReject (c := c) basis zeta hr f g a L)) := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : Fintype (WeightedNewLCTestSample (F := F) m m1 c t r) :=
    weightedNewLCTestSampleFintype m m1 c t r
  calc
    Probability.avg (newLDTBaseHadRejectProb hr
        (fun bw : (Fin m → F) × (Fin c × Fin m1 → F) =>
          g (a, bw.1) bw.2)) =
        Probability.avg (fun _ : HomogeneousHadamardQuery t =>
          Probability.avg (newLDTBaseHadRejectProb hr
            (fun bw : (Fin m → F) × (Fin c × Fin m1 → F) =>
              g (a, bw.1) bw.2))) := by
      rw [Probability.avg_const]
    _ ≤ Probability.avg (fun L : HomogeneousHadamardQuery t =>
          Probability.eventProb (weightedNewLCReject (c := c) basis zeta hr f g a L)) := by
      apply Probability.avg_le_avg
      intro L
      change Probability.avg (fun bw : (Fin m → F) × (Fin c × Fin m1 → F) =>
        Probability.eventProb (fun h : DegreeHadamardTestSample t r =>
          ¬ degreeHadamardTestAccept hr (g (a, bw.1) bw.2) h)) ≤
          Probability.eventProb (weightedNewLCReject (c := c) basis zeta hr f g a L)
      exact weightedNewLC_lineHadRejectProb_avg_le_weightedNewLCReject
        hroom basis zeta hr f g a L

/-- Markov's inequality for the line Hadamard test: the probability over `(b, w)` that its
rejection probability is at least `1/20` is at most `R/(1/20)`, with `R` the NewLC rejection
probability averaged over `L`. -/
theorem newLC_lineHadRejectBad_eventProb_le_reject_avg_div
    {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F]
    (hroom : c + 1 < Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F) (hr : 1 ≤ r)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (a : Fin m → F) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    letI : Fintype (WeightedNewLCTestSample (F := F) m m1 c t r) :=
      weightedNewLCTestSampleFintype m m1 c t r
    Probability.eventProb (fun bw : (Fin m → F) × (Fin c × Fin m1 → F) =>
      (1 / 20 : ℝ) ≤ newLDTBaseHadRejectProb hr
        (fun bw => g (a, bw.1) bw.2) bw) ≤
      Probability.avg (fun L : HomogeneousHadamardQuery t =>
        Probability.eventProb (weightedNewLCReject (c := c) basis zeta hr f g a L)) /
          (1 / 20 : ℝ) := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : Fintype (WeightedNewLCTestSample (F := F) m m1 c t r) :=
    weightedNewLCTestSampleFintype m m1 c t r
  let h : (Fin m → F) × (Fin c × Fin m1 → F) → ℝ :=
    newLDTBaseHadRejectProb hr (fun bw => g (a, bw.1) bw.2)
  have hnonneg : ∀ bw, 0 ≤ h bw := fun bw => Probability.eventProb_nonneg _
  calc
    Probability.eventProb (fun bw : (Fin m → F) × (Fin c × Fin m1 → F) =>
        (1 / 20 : ℝ) ≤ h bw) =
        Probability.avg (fun bw => if (1 / 20 : ℝ) ≤ h bw then 1 else 0) := by
      rfl
    _ ≤ Probability.avg h / (1 / 20 : ℝ) :=
      Probability.avg_indicator_ge_le_div_avg h hnonneg (1 / 20) (by norm_num)
    _ ≤ Probability.avg (fun L : HomogeneousHadamardQuery t =>
          Probability.eventProb (weightedNewLCReject (c := c) basis zeta hr f g a L)) /
            (1 / 20 : ℝ) := by
      apply div_le_div_of_nonneg_right
      · exact newLC_lineHadRejectProb_avg_le_reject_avg hroom basis zeta hr f g a
      · norm_num

/-- The disagreement estimate of Claim C.1: the received line tables differ from the Hadamard
encoding of their decoding, averaged over `(b, w)` and `L`, with probability at most
`2(3R + R/(1/20))`, where `R` is the NewLC rejection probability averaged over `L`. Combines
`newLC_lineCorrection_homogeneousDisagreement_avg_le` with the two lemmas above. -/
theorem newLC_lineCorrection_homogeneousDisagreement_avg_le_reject_avg
    {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F]
    (hroom : c + 1 < Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F) (hr : 1 ≤ r)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (a : Fin m → F) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    letI : Fintype (WeightedNewLCTestSample (F := F) m m1 c t r) :=
      weightedNewLCTestSampleFintype m m1 c t r
    Probability.avg (fun bw : (Fin m → F) × (Fin c × Fin m1 → F) =>
      Probability.eventProb (fun L : HomogeneousHadamardQuery t =>
        g (a, bw.1) bw.2 (homogeneousHadamardDegreeQuery hr L) ≠
          degreeHadamardEncode
            (basis.repr (newLDTLineCorrection basis g (a, bw.1) bw.2))
            (homogeneousHadamardDegreeQuery hr L))) ≤
      2 * (3 * Probability.avg (fun L : HomogeneousHadamardQuery t =>
        Probability.eventProb (weightedNewLCReject (c := c) basis zeta hr f g a L)) +
        Probability.avg (fun L : HomogeneousHadamardQuery t =>
          Probability.eventProb (weightedNewLCReject (c := c) basis zeta hr f g a L)) /
          (1 / 20 : ℝ)) := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : Fintype (WeightedNewLCTestSample (F := F) m m1 c t r) :=
    weightedNewLCTestSampleFintype m m1 c t r
  let h : (Fin m → F) × (Fin c × Fin m1 → F) →
      DegreeHadamardQuery t r → ZMod 2 := fun bw => g (a, bw.1) bw.2
  let R : ℝ := Probability.avg (fun L : HomogeneousHadamardQuery t =>
    Probability.eventProb (weightedNewLCReject (c := c) basis zeta hr f g a L))
  have hmass : Probability.avg (newLDTBaseHadRejectProb hr h) ≤ R := by
    exact newLC_lineHadRejectProb_avg_le_reject_avg hroom basis zeta hr f g a
  have hbad : Probability.eventProb (fun bw : (Fin m → F) × (Fin c × Fin m1 → F) =>
      (1 / 20 : ℝ) ≤ newLDTBaseHadRejectProb hr h bw) ≤ R / (1 / 20 : ℝ) := by
    exact newLC_lineHadRejectBad_eventProb_le_reject_avg_div hroom basis zeta hr f g a
  calc
    Probability.avg (fun bw : (Fin m → F) × (Fin c × Fin m1 → F) =>
        Probability.eventProb (fun L : HomogeneousHadamardQuery t =>
          g (a, bw.1) bw.2 (homogeneousHadamardDegreeQuery hr L) ≠
            degreeHadamardEncode
              (basis.repr (newLDTLineCorrection basis g (a, bw.1) bw.2))
              (homogeneousHadamardDegreeQuery hr L))) ≤
        2 * (3 * Probability.avg (newLDTBaseHadRejectProb hr h) +
          Probability.eventProb (fun bw =>
            (1 / 20 : ℝ) ≤ newLDTBaseHadRejectProb hr h bw)) := by
      exact newLC_lineCorrection_homogeneousDisagreement_avg_le basis hr g a
    _ ≤ 2 * (3 * R + R / (1 / 20 : ℝ)) := by
      nlinarith

/-- The rejection probability of the barycentric binary syntax test on the received line tables,
averaged over `b` and the query, is at most the NewLC rejection probability averaged over `L`
(the syntax test is the second part of `weightedNewLCReject`). -/
theorem newLC_syntaxReject_avg_le_reject_avg
    {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F]
    (hroom : c + 1 < Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F) (hr : 1 ≤ r)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (a : Fin m → F) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    letI : Fintype (WeightedNewLCTestSample (F := F) m m1 c t r) :=
      weightedNewLCTestSampleFintype m m1 c t r
    Probability.avg (fun b : Fin m → F =>
      Probability.eventProb (fun p : (((Fin c × Fin m1 → F) × (Fin c × Fin m1 → F)) ×
        (Fin (c + 2) ↪ F)) × HomogeneousHadamardQuery t =>
        weightedLowDegreeBinaryTestValue basis hr p.1.2 (fun w => g (a, b) w)
          p.1.1.1 p.1.1.2 p.2 ≠ 0)) ≤
      Probability.avg (fun L : HomogeneousHadamardQuery t =>
        Probability.eventProb (weightedNewLCReject (c := c) basis zeta hr f g a L)) := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : Fintype (WeightedNewLCTestSample (F := F) m m1 c t r) :=
    weightedNewLCTestSampleFintype m m1 c t r
  let Raw := ((Fin c × Fin m1 → F) × (Fin c × Fin m1 → F)) ×
    (Fin (c + 2) ↪ F)
  have hcard : c + 2 ≤ Fintype.card F := by omega
  let alpha0 : Fin (c + 2) ↪ F :=
    (Fin.castLEEmb hcard).trans (Fintype.equivFin F).symm.toEmbedding
  let : Nonempty Raw := ⟨((fun _ => 0, fun _ => 0), alpha0)⟩
  let E : (Fin m → F) → HomogeneousHadamardQuery t → Raw → Prop :=
    fun b L p => weightedLowDegreeBinaryTestValue basis hr p.2
      (fun w => g (a, b) w) p.1.1 p.1.2 L ≠ 0
  let e : Raw × HomogeneousHadamardQuery t ≃
      HomogeneousHadamardQuery t × Raw := Equiv.prodComm _ _
  have hswap : ∀ b : Fin m → F,
      Probability.eventProb (fun p : Raw × HomogeneousHadamardQuery t => E b p.2 p.1) =
        Probability.eventProb (fun p : HomogeneousHadamardQuery t × Raw => E b p.1 p.2) := by
    intro b
    exact PCP.DFKRS.DHK.eventProb_comp_equiv e (fun p => E b p.1 p.2)
  calc
    Probability.avg (fun b : Fin m → F =>
        Probability.eventProb (fun p : (((Fin c × Fin m1 → F) × (Fin c × Fin m1 → F)) ×
          (Fin (c + 2) ↪ F)) × HomogeneousHadamardQuery t =>
          weightedLowDegreeBinaryTestValue basis hr p.1.2 (fun w => g (a, b) w)
            p.1.1.1 p.1.1.2 p.2 ≠ 0)) =
        Probability.avg (fun b : Fin m → F =>
          Probability.eventProb (fun p : HomogeneousHadamardQuery t × Raw => E b p.1 p.2)) := by
      exact congrArg Probability.avg (funext hswap)
    _ = Probability.avg (fun p : (Fin m → F) × HomogeneousHadamardQuery t =>
          Probability.eventProb (fun raw : Raw => E p.1 p.2 raw)) := by
      exact avg_eventProb_pair_eq_avg_product_eventProb E
    _ = Probability.avg (fun b : Fin m → F =>
          Probability.avg (fun L : HomogeneousHadamardQuery t =>
            Probability.eventProb (fun raw : Raw => E b L raw))) := by
      exact Probability.avg_prod_eq_avg_avg (fun b : Fin m → F =>
        fun L : HomogeneousHadamardQuery t =>
          Probability.eventProb (fun raw : Raw => E b L raw))
    _ = Probability.avg (fun L : HomogeneousHadamardQuery t =>
          Probability.avg (fun b : Fin m → F =>
            Probability.eventProb (fun raw : Raw => E b L raw))) := by
      rw [Probability.avg_avg_comm]
    _ ≤ Probability.avg (fun L : HomogeneousHadamardQuery t =>
          Probability.eventProb (weightedNewLCReject (c := c) basis zeta hr f g a L)) := by
      apply Probability.avg_le_avg
      intro L
      exact weightedNewLC_syntaxRejectProb_avg_le_weightedNewLCReject basis zeta hr f g a L

/-- Two ways of writing the disagreement between the received line tables and the encoding of
their decoding (sampling `b` outside, or `(b, w)` jointly) give the same average. -/
theorem newLC_lineError_avg_eq_homogeneousDisagreement_avg
    {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (a : Fin m → F) :
    Probability.avg (fun b : Fin m → F =>
      Probability.eventProb (fun p : (Fin c × Fin m1 → F) × HomogeneousHadamardQuery t =>
        g (a, b) p.1 (homogeneousHadamardDegreeQuery hr p.2) ≠
          degreeHadamardEncode
            (basis.repr (newLDTLineCorrection basis g (a, b) p.1))
            (homogeneousHadamardDegreeQuery hr p.2))) =
      Probability.avg (fun bw : (Fin m → F) × (Fin c × Fin m1 → F) =>
        Probability.eventProb (fun L : HomogeneousHadamardQuery t =>
          g (a, bw.1) bw.2 (homogeneousHadamardDegreeQuery hr L) ≠
            degreeHadamardEncode
              (basis.repr (newLDTLineCorrection basis g (a, bw.1) bw.2))
              (homogeneousHadamardDegreeQuery hr L))) := by
  exact avg_eventProb_pair_eq_avg_product_eventProb (fun b u L =>
    g (a, b) u (homogeneousHadamardDegreeQuery hr L) ≠
      degreeHadamardEncode
        (basis.repr (newLDTLineCorrection basis g (a, b) u))
        (homogeneousHadamardDegreeQuery hr L))

/-- The decoded line table passes the weighted field test except with small probability: half its
averaged rejection probability is at most `R + (c + 2) · 2(3R + R/(1/20))`, with `R` the NewLC
rejection probability averaged over `L`. -/
theorem weightedNewLC_lineCorrection_weightedFieldReject_half_avg_le_reject_avg
    {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F]
    (hroom : c + 1 < Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F) (hr : 1 ≤ r)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (a : Fin m → F) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    letI : Fintype (WeightedNewLCTestSample (F := F) m m1 c t r) :=
      weightedNewLCTestSampleFintype m m1 c t r
    (1 / 2 : ℝ) * Probability.avg (fun b : Fin m → F =>
      Probability.eventProb (fun p : ((Fin c × Fin m1 → F) × (Fin c × Fin m1 → F)) ×
        (Fin (c + 2) ↪ F) =>
        weightedLowDegreeTestValue p.2 (newLDTLineCorrection basis g (a, b))
          p.1.1 p.1.2 ≠ 0)) ≤
      Probability.avg (fun L : HomogeneousHadamardQuery t =>
        Probability.eventProb (weightedNewLCReject (c := c) basis zeta hr f g a L)) +
        (c + 2 : ℝ) *
          (2 * (3 * Probability.avg (fun L : HomogeneousHadamardQuery t =>
            Probability.eventProb (weightedNewLCReject (c := c) basis zeta hr f g a L)) +
            Probability.avg (fun L : HomogeneousHadamardQuery t =>
              Probability.eventProb (weightedNewLCReject (c := c) basis zeta hr f g a L)) /
              (1 / 20 : ℝ))) := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : Fintype (WeightedNewLCTestSample (F := F) m m1 c t r) :=
    weightedNewLCTestSampleFintype m m1 c t r
  let R : ℝ := Probability.avg (fun L : HomogeneousHadamardQuery t =>
    Probability.eventProb (weightedNewLCReject (c := c) basis zeta hr f g a L))
  have hsyntax : Probability.avg (fun b : Fin m → F =>
      Probability.eventProb (fun p : (((Fin c × Fin m1 → F) × (Fin c × Fin m1 → F)) ×
        (Fin (c + 2) ↪ F)) × HomogeneousHadamardQuery t =>
        weightedLowDegreeBinaryTestValue basis hr p.1.2 (fun w => g (a, b) w)
          p.1.1.1 p.1.1.2 p.2 ≠ 0)) ≤ R := by
    exact newLC_syntaxReject_avg_le_reject_avg hroom basis zeta hr f g a
  have hline : Probability.avg (fun b : Fin m → F =>
      Probability.eventProb (fun p : (Fin c × Fin m1 → F) × HomogeneousHadamardQuery t =>
        g (a, b) p.1 (homogeneousHadamardDegreeQuery hr p.2) ≠
          degreeHadamardEncode
            (basis.repr (newLDTLineCorrection basis g (a, b) p.1))
            (homogeneousHadamardDegreeQuery hr p.2))) ≤
      2 * (3 * R + R / (1 / 20 : ℝ)) := by
    rw [newLC_lineError_avg_eq_homogeneousDisagreement_avg basis hr g a]
    exact newLC_lineCorrection_homogeneousDisagreement_avg_le_reject_avg
      hroom basis zeta hr f g a
  calc
    (1 / 2 : ℝ) * Probability.avg (fun b : Fin m → F =>
        Probability.eventProb (fun p : ((Fin c × Fin m1 → F) × (Fin c × Fin m1 → F)) ×
          (Fin (c + 2) ↪ F) =>
          weightedLowDegreeTestValue p.2 (newLDTLineCorrection basis g (a, b))
            p.1.1 p.1.2 ≠ 0)) ≤
        Probability.avg (fun b : Fin m → F =>
          Probability.eventProb (fun p : (((Fin c × Fin m1 → F) × (Fin c × Fin m1 → F)) ×
            (Fin (c + 2) ↪ F)) × HomogeneousHadamardQuery t =>
            weightedLowDegreeBinaryTestValue basis hr p.1.2 (fun w => g (a, b) w)
              p.1.1.1 p.1.1.2 p.2 ≠ 0)) +
          (c + 2 : ℝ) * Probability.avg (fun b : Fin m → F =>
            Probability.eventProb (fun p : (Fin c × Fin m1 → F) × HomogeneousHadamardQuery t =>
              g (a, b) p.1 (homogeneousHadamardDegreeQuery hr p.2) ≠
                degreeHadamardEncode
                  (basis.repr (newLDTLineCorrection basis g (a, b) p.1))
                  (homogeneousHadamardDegreeQuery hr p.2))) :=
      weightedNewLC_lineCorrection_weightedFieldReject_half_avg_le hroom basis hr g a
    _ ≤ R + (c + 2 : ℝ) * (2 * (3 * R + R / (1 / 20 : ℝ))) := by
      have hc : 0 ≤ (c + 2 : ℝ) := by positivity
      gcongr

/-! ### Proximity of the decoded line table to a line polynomial -/

/-- Lemma 3.3 at a fixed base point, before Markov's inequality: the decoded line table differs
from the selected line polynomial `newLDTLinePolynomial`, on average over the direction `b`, with
probability at most `2ρ` times the averaged weighted rejection probability plus the probability
that `ρ` times the weighted rejection probability is at least `1/100000`, where
`ρ = (|F| - (c + 1))/|F|`. -/
theorem newLC_linePolynomial_eventProb_avg_le_weightedReject_add_bad
    {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F]
    (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (a : Fin m → F) :
    Probability.avg (fun b : Fin m → F =>
      Probability.eventProb (fun w : Fin c × Fin m1 → F =>
        newLDTLineCorrection basis g (a, b) w ≠
          MvPolynomial.eval w (newLDTLinePolynomial hroom hfield basis g (a, b)))) ≤
      2 * (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
        Probability.avg (fun b : Fin m → F => newLDTLineWeightedRejectProb basis g (a, b)) +
        Probability.eventProb (fun b : Fin m → F =>
          (1 / 100000 : ℝ) ≤
            (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
              newLDTLineWeightedRejectProb basis g (a, b)) := by
  classical
  let rho : ℝ := ((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)
  have hreject_nonneg : ∀ b, 0 ≤ newLDTLineWeightedRejectProb basis g (a, b) := by
    intro b
    exact Probability.eventProb_nonneg _
  have hdisagree_le_one : ∀ b : Fin m → F,
      Probability.eventProb (fun w : Fin c × Fin m1 → F =>
        newLDTLineCorrection basis g (a, b) w ≠
          MvPolynomial.eval w (newLDTLinePolynomial hroom hfield basis g (a, b))) ≤ 1 := by
    intro b
    let _ : Nonempty (Fin c × Fin m1 → F) := ⟨fun _ => 0⟩
    calc
      Probability.eventProb (fun w : Fin c × Fin m1 → F =>
          newLDTLineCorrection basis g (a, b) w ≠
            MvPolynomial.eval w (newLDTLinePolynomial hroom hfield basis g (a, b))) ≤
          Probability.eventProb (fun _ : Fin c × Fin m1 → F => True) :=
        Probability.eventProb_mono (fun _ _ => True.intro)
      _ = 1 := by simp [Probability.eventProb_const, Probability.propIndicator]
  calc
    Probability.avg (fun b : Fin m → F =>
        Probability.eventProb (fun w : Fin c × Fin m1 → F =>
          newLDTLineCorrection basis g (a, b) w ≠
            MvPolynomial.eval w (newLDTLinePolynomial hroom hfield basis g (a, b)))) ≤
        Probability.avg (fun b =>
          2 * rho * newLDTLineWeightedRejectProb basis g (a, b) +
            if (1 / 100000 : ℝ) ≤ rho * newLDTLineWeightedRejectProb basis g (a, b)
            then 1 else 0) := by
      apply Probability.avg_le_avg
      intro b
      by_cases hbad : (1 / 100000 : ℝ) ≤ rho * newLDTLineWeightedRejectProb basis g (a, b)
      · rw [ite_eq_left hbad]
        exact hdisagree_le_one b |>.trans (by
          have hrho_nonneg : 0 ≤ rho := by
            dsimp [rho]
            positivity
          nlinarith [hreject_nonneg b])
      · rw [ite_eq_right hbad]
        simpa only [rho, add_zero] using
          newLDTLinePolynomial_eventProb_le_of_small hroom hfield basis g (a, b)
            (le_of_lt (lt_of_not_ge hbad))
    _ = 2 * rho * Probability.avg (fun b : Fin m → F =>
          newLDTLineWeightedRejectProb basis g (a, b)) +
        Probability.avg (fun b =>
          if (1 / 100000 : ℝ) ≤ rho * newLDTLineWeightedRejectProb basis g (a, b)
          then 1 else 0) := by
      rw [Probability.avg_add, Probability.avg_mul_left]
    _ = 2 * rho * Probability.avg (fun b : Fin m → F =>
          newLDTLineWeightedRejectProb basis g (a, b)) +
        Probability.eventProb (fun b : Fin m → F =>
          (1 / 100000 : ℝ) ≤ rho * newLDTLineWeightedRejectProb basis g (a, b)) := by
      rfl

/-- Markov's inequality for the exceptional directions in Lemma 3.3: the probability over `b` that
`ρ` times the weighted rejection probability is at least `1/100000` is at most its average divided
by `1/100000`. -/
theorem newLC_lineWeightedRejectBad_eventProb_le_div_avg
    {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (a : Fin m → F) :
    Probability.eventProb (fun b : Fin m → F =>
      (1 / 100000 : ℝ) ≤
        (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
          newLDTLineWeightedRejectProb basis g (a, b)) ≤
      (Probability.avg (fun b : Fin m → F =>
        (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
          newLDTLineWeightedRejectProb basis g (a, b))) / (1 / 100000 : ℝ) := by
  let rho : ℝ := ((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)
  let h : (Fin m → F) → ℝ := fun b =>
    rho * newLDTLineWeightedRejectProb basis g (a, b)
  have hnonneg : ∀ b, 0 ≤ h b := by
    intro b
    apply mul_nonneg
    · dsimp [rho]
      positivity
    · exact Probability.eventProb_nonneg _
  calc
    Probability.eventProb (fun b : Fin m → F => (1 / 100000 : ℝ) ≤ h b) =
        Probability.avg (fun b => if (1 / 100000 : ℝ) ≤ h b then 1 else 0) := by
      rfl
    _ ≤ Probability.avg h / (1 / 100000 : ℝ) :=
      Probability.avg_indicator_ge_le_div_avg h hnonneg (1 / 100000) (by norm_num)

/-- Lemma 3.3 at a fixed base point: the decoded line table differs from the selected line
polynomial, on average over `b`, with probability at most `2ρW + ρW/(1/100000)`, where `W` is the
weighted field-test rejection probability of the decoded table averaged over `b`. -/
theorem newLC_linePolynomial_eventProb_avg_le_weightedReject
    {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F]
    (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (a : Fin m → F) :
    Probability.avg (fun b : Fin m → F =>
      Probability.eventProb (fun w : Fin c × Fin m1 → F =>
        newLDTLineCorrection basis g (a, b) w ≠
          MvPolynomial.eval w (newLDTLinePolynomial hroom hfield basis g (a, b)))) ≤
      2 * (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
        Probability.avg (fun b : Fin m → F => newLDTLineWeightedRejectProb basis g (a, b)) +
        (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
          Probability.avg (fun b : Fin m → F => newLDTLineWeightedRejectProb basis g (a, b)) /
            (1 / 100000 : ℝ) := by
  let rho : ℝ := ((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)
  have hsplit := newLC_linePolynomial_eventProb_avg_le_weightedReject_add_bad
    hroom hfield basis g a
  have hbad := newLC_lineWeightedRejectBad_eventProb_le_div_avg basis g a
  calc
    Probability.avg (fun b : Fin m → F =>
        Probability.eventProb (fun w : Fin c × Fin m1 → F =>
          newLDTLineCorrection basis g (a, b) w ≠
            MvPolynomial.eval w (newLDTLinePolynomial hroom hfield basis g (a, b)))) ≤
        2 * rho * Probability.avg (fun b : Fin m → F =>
          newLDTLineWeightedRejectProb basis g (a, b)) +
          Probability.eventProb (fun b : Fin m → F =>
            (1 / 100000 : ℝ) ≤ rho * newLDTLineWeightedRejectProb basis g (a, b)) := by
      exact hsplit
    _ ≤ 2 * rho * Probability.avg (fun b : Fin m → F =>
          newLDTLineWeightedRejectProb basis g (a, b)) +
        (Probability.avg (fun b : Fin m → F =>
          rho * newLDTLineWeightedRejectProb basis g (a, b))) / (1 / 100000 : ℝ) := by
      gcongr
    _ = 2 * rho * Probability.avg (fun b : Fin m → F =>
          newLDTLineWeightedRejectProb basis g (a, b)) +
        rho * Probability.avg (fun b : Fin m → F =>
          newLDTLineWeightedRejectProb basis g (a, b)) / (1 / 100000 : ℝ) := by
      rw [Probability.avg_mul_left]

/-- Lemma 3.3 with the bound of
`weightedNewLC_lineCorrection_weightedFieldReject_half_avg_le_reject_avg` substituted: the
disagreement with the selected line polynomial is at most `2ρ(2D) + ρ(2D)/(1/100000)`, where
`D = R + (c + 2) · 2(3R + R/(1/20))`. -/
theorem newLC_linePolynomial_eventProb_avg_le_reject_avg
    {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F]
    (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F) (hr : 1 ≤ r)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (a : Fin m → F) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    letI : Fintype (WeightedNewLCTestSample (F := F) m m1 c t r) :=
      weightedNewLCTestSampleFintype m m1 c t r
    let R : ℝ := Probability.avg (fun L : HomogeneousHadamardQuery t =>
      Probability.eventProb (weightedNewLCReject (c := c) basis zeta hr f g a L))
    let D : ℝ := R + (c + 2 : ℝ) * (2 * (3 * R + R / (1 / 20 : ℝ)))
    Probability.avg (fun b : Fin m → F =>
      Probability.eventProb (fun w : Fin c × Fin m1 → F =>
        newLDTLineCorrection basis g (a, b) w ≠
          MvPolynomial.eval w (newLDTLinePolynomial hroom hfield basis g (a, b)))) ≤
      2 * (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
          (2 * D) +
        (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
          (2 * D) / (1 / 100000 : ℝ) := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : Fintype (WeightedNewLCTestSample (F := F) m m1 c t r) :=
    weightedNewLCTestSampleFintype m m1 c t r
  let R : ℝ := Probability.avg (fun L : HomogeneousHadamardQuery t =>
    Probability.eventProb (weightedNewLCReject (c := c) basis zeta hr f g a L))
  let D : ℝ := R + (c + 2 : ℝ) * (2 * (3 * R + R / (1 / 20 : ℝ)))
  let rho : ℝ := ((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)
  have hfieldReject :=
    weightedNewLC_lineCorrection_weightedFieldReject_half_avg_le_reject_avg
      hroom basis zeta hr f g a
  have hA : Probability.avg (fun b : Fin m → F =>
      newLDTLineWeightedRejectProb basis g (a, b)) ≤ 2 * D := by
    change (1 / 2 : ℝ) * Probability.avg (fun b : Fin m → F =>
      newLDTLineWeightedRejectProb basis g (a, b)) ≤ D at hfieldReject
    nlinarith
  have hpoly := newLC_linePolynomial_eventProb_avg_le_weightedReject
    hroom hfield basis g a
  have hrho : 0 ≤ rho := by
    dsimp [rho]
    positivity
  calc
    Probability.avg (fun b : Fin m → F =>
        Probability.eventProb (fun w : Fin c × Fin m1 → F =>
          newLDTLineCorrection basis g (a, b) w ≠
            MvPolynomial.eval w (newLDTLinePolynomial hroom hfield basis g (a, b)))) ≤
        2 * rho * Probability.avg (fun b : Fin m → F =>
          newLDTLineWeightedRejectProb basis g (a, b)) +
          rho * Probability.avg (fun b : Fin m → F =>
            newLDTLineWeightedRejectProb basis g (a, b)) / (1 / 100000 : ℝ) := hpoly
    _ ≤ 2 * rho * (2 * D) + rho * (2 * D) / (1 / 100000 : ℝ) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left hA (by positivity)
      · exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hA hrho) (by norm_num)

/-- Lemma 3.4 at a fixed base point: the standard local correction of the decoded line table at
`Φ(λ)` differs from the composed line polynomial at `λ`, on average over `b`, with probability at
most `c + 1` times the disagreement of the decoded table with the selected line polynomial. -/
theorem newLC_lineLocalCorrection_eventProb_avg_le_composedPolynomial
    {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F] [CharP F 2]
    (hc : Even c) {zeta : F} (hzeta : IsPrimitiveRoot zeta (c + 1))
    (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (a : Fin m → F) (lambda : F) :
    Probability.avg (fun b : Fin m → F =>
      Probability.eventProb (fun v : Fin c × Fin m1 → F =>
        standardLocalCorrectionValue (c := c) zeta
          (newLDTLineCorrection basis g (a, b)) (setMultilinearPoint m1 c lambda) v ≠
            (newLDTLineComposedPolynomial hroom hfield basis g (a, b)).eval lambda)) ≤
      (c + 1 : ℝ) * Probability.avg (fun b : Fin m → F =>
        Probability.eventProb (fun w : Fin c × Fin m1 → F =>
          newLDTLineCorrection basis g (a, b) w ≠
            MvPolynomial.eval w (newLDTLinePolynomial hroom hfield basis g (a, b)))) := by
  calc
    Probability.avg (fun b : Fin m → F =>
        Probability.eventProb (fun v : Fin c × Fin m1 → F =>
          standardLocalCorrectionValue (c := c) zeta
            (newLDTLineCorrection basis g (a, b)) (setMultilinearPoint m1 c lambda) v ≠
              (newLDTLineComposedPolynomial hroom hfield basis g (a, b)).eval lambda)) ≤
        Probability.avg (fun b => (c + 1 : ℝ) *
          Probability.eventProb (fun w : Fin c × Fin m1 → F =>
            newLDTLineCorrection basis g (a, b) w ≠
              MvPolynomial.eval w (newLDTLinePolynomial hroom hfield basis g (a, b)))) := by
      apply Probability.avg_le_avg
      intro b
      exact newLDTLineLocalCorrection_eventProb_le_composedPolynomial hc hzeta
        hroom hfield basis g (a, b) lambda
    _ = (c + 1 : ℝ) * Probability.avg (fun b : Fin m → F =>
          Probability.eventProb (fun w : Fin c × Fin m1 → F =>
            newLDTLineCorrection basis g (a, b) w ≠
              MvPolynomial.eval w (newLDTLinePolynomial hroom hfield basis g (a, b)))) := by
      rw [Probability.avg_mul_left]

/-- The first step of Claim C.1 at a fixed base point: the local correction of the received line
tables at `Φ(λ)` differs from the encoding of the composed line polynomial at `λ` with probability
at most that of the decoded table plus `c + 1` times the disagreement between the received tables
and the encoding of their decoding. -/
theorem newLC_lineReceivedLocalCorrection_eventProb_avg_le
    {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F]
    {zeta : F} (hzeta : IsPrimitiveRoot zeta (c + 1))
    (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (a : Fin m → F) (lambda : F) :
    Probability.avg (fun b : Fin m → F =>
      Probability.eventProb (fun p : (Fin c × Fin m1 → F) × HomogeneousHadamardQuery t =>
        standardLocalCorrectionValue (K := F) (A := ZMod 2) (c := c) zeta
            (fun w => g (a, b) w (homogeneousHadamardDegreeQuery hr p.2))
            (setMultilinearPoint m1 c lambda) p.1 ≠
          degreeHadamardEncode
            (basis.repr ((newLDTLineComposedPolynomial hroom hfield basis g (a, b)).eval lambda))
            (homogeneousHadamardDegreeQuery hr p.2))) ≤
      Probability.avg (fun b : Fin m → F =>
        Probability.eventProb (fun v : Fin c × Fin m1 → F =>
          standardLocalCorrectionValue (c := c) zeta
              (newLDTLineCorrection basis g (a, b)) (setMultilinearPoint m1 c lambda) v ≠
            (newLDTLineComposedPolynomial hroom hfield basis g (a, b)).eval lambda)) +
        (c + 1 : ℝ) * Probability.avg (fun bw : (Fin m → F) × (Fin c × Fin m1 → F) =>
          Probability.eventProb (fun L : HomogeneousHadamardQuery t =>
            g (a, bw.1) bw.2 (homogeneousHadamardDegreeQuery hr L) ≠
              degreeHadamardEncode
                (basis.repr (newLDTLineCorrection basis g (a, bw.1) bw.2))
                (homogeneousHadamardDegreeQuery hr L))) := by
  calc
    Probability.avg (fun b : Fin m → F =>
        Probability.eventProb (fun p : (Fin c × Fin m1 → F) × HomogeneousHadamardQuery t =>
          standardLocalCorrectionValue (K := F) (A := ZMod 2) (c := c) zeta
              (fun w => g (a, b) w (homogeneousHadamardDegreeQuery hr p.2))
              (setMultilinearPoint m1 c lambda) p.1 ≠
            degreeHadamardEncode
              (basis.repr ((newLDTLineComposedPolynomial hroom hfield basis g (a, b)).eval lambda))
              (homogeneousHadamardDegreeQuery hr p.2))) ≤
        Probability.avg (fun b =>
          Probability.eventProb (fun v : Fin c × Fin m1 → F =>
            standardLocalCorrectionValue (c := c) zeta
                (newLDTLineCorrection basis g (a, b)) (setMultilinearPoint m1 c lambda) v ≠
              (newLDTLineComposedPolynomial hroom hfield basis g (a, b)).eval lambda) +
            (c + 1 : ℝ) * Probability.eventProb
              (fun p : (Fin c × Fin m1 → F) × HomogeneousHadamardQuery t =>
                g (a, b) p.1 (homogeneousHadamardDegreeQuery hr p.2) ≠
                  degreeHadamardEncode (basis.repr (newLDTLineCorrection basis g (a, b) p.1))
                    (homogeneousHadamardDegreeQuery hr p.2))) := by
      apply Probability.avg_le_avg
      intro b
      exact standardLocalCorrectionValue_received_eventProb_le basis hr hzeta
        (fun L w => g (a, b) w (homogeneousHadamardDegreeQuery hr L))
        (newLDTLineCorrection basis g (a, b)) (setMultilinearPoint m1 c lambda)
        ((newLDTLineComposedPolynomial hroom hfield basis g (a, b)).eval lambda)
    _ = Probability.avg (fun b : Fin m → F =>
          Probability.eventProb (fun v : Fin c × Fin m1 → F =>
            standardLocalCorrectionValue (c := c) zeta
                (newLDTLineCorrection basis g (a, b)) (setMultilinearPoint m1 c lambda) v ≠
              (newLDTLineComposedPolynomial hroom hfield basis g (a, b)).eval lambda)) +
        (c + 1 : ℝ) * Probability.avg (fun bw : (Fin m → F) × (Fin c × Fin m1 → F) =>
          Probability.eventProb (fun L : HomogeneousHadamardQuery t =>
            g (a, bw.1) bw.2 (homogeneousHadamardDegreeQuery hr L) ≠
              degreeHadamardEncode
                (basis.repr (newLDTLineCorrection basis g (a, bw.1) bw.2))
                (homogeneousHadamardDegreeQuery hr L))) := by
      rw [Probability.avg_add, Probability.avg_mul_left]
      rw [avg_eventProb_pair_eq_avg_product_eventProb (fun b w L =>
        g (a, b) w (homogeneousHadamardDegreeQuery hr L) ≠
          degreeHadamardEncode (basis.repr (newLDTLineCorrection basis g (a, b) w))
            (homogeneousHadamardDegreeQuery hr L))]

/-- Claim C.1 (Appendix C): at a fixed base point `a` and parameter `λ`, the standard local
correction of the received line tables differs from the Hadamard encoding of the composed line
polynomial at `λ`, averaged over `b`, the table address and the query, with probability at most
`(c + 1)E + (c + 1) · 2(3R + R/(1/20))`, where `R` is the NewLC rejection probability averaged
over `L`, `ρ = (|F| - (c + 1))/|F|`, `D = R + (c + 2) · 2(3R + R/(1/20))` and
`E = 2ρ(2D) + ρ(2D)/(1/100000)`. -/
theorem newLC_claimC1_receivedLocalCorrection_avg_le
    {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F] [CharP F 2]
    (hc : Even c) {zeta : F} (hzeta : IsPrimitiveRoot zeta (c + 1))
    (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (a : Fin m → F) (lambda : F) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    letI : Fintype (WeightedNewLCTestSample (F := F) m m1 c t r) :=
      weightedNewLCTestSampleFintype m m1 c t r
    let R : ℝ := Probability.avg (fun L : HomogeneousHadamardQuery t =>
      Probability.eventProb (weightedNewLCReject (c := c) basis zeta hr f g a L))
    let D : ℝ := R + (c + 2 : ℝ) * (2 * (3 * R + R / (1 / 20 : ℝ)))
    let E : ℝ := 2 * (((Fintype.card F - (c + 1) : ℕ) : ℝ) /
        (Fintype.card F : ℝ)) * (2 * D) +
      (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
        (2 * D) / (1 / 100000 : ℝ)
    Probability.avg (fun b : Fin m → F =>
      Probability.eventProb (fun p : (Fin c × Fin m1 → F) × HomogeneousHadamardQuery t =>
        standardLocalCorrectionValue (K := F) (A := ZMod 2) (c := c) zeta
            (fun w => g (a, b) w (homogeneousHadamardDegreeQuery hr p.2))
            (setMultilinearPoint m1 c lambda) p.1 ≠
          degreeHadamardEncode
            (basis.repr ((newLDTLineComposedPolynomial hroom hfield basis g (a, b)).eval lambda))
            (homogeneousHadamardDegreeQuery hr p.2))) ≤
      (c + 1 : ℝ) * E + (c + 1 : ℝ) * (2 * (3 * R + R / (1 / 20 : ℝ))) := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : Fintype (WeightedNewLCTestSample (F := F) m m1 c t r) :=
    weightedNewLCTestSampleFintype m m1 c t r
  let R : ℝ := Probability.avg (fun L : HomogeneousHadamardQuery t =>
    Probability.eventProb (weightedNewLCReject (c := c) basis zeta hr f g a L))
  let D : ℝ := R + (c + 2 : ℝ) * (2 * (3 * R + R / (1 / 20 : ℝ)))
  let E : ℝ := 2 * (((Fintype.card F - (c + 1) : ℕ) : ℝ) /
      (Fintype.card F : ℝ)) * (2 * D) +
    (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
      (2 * D) / (1 / 100000 : ℝ)
  have hreceived := newLC_lineReceivedLocalCorrection_eventProb_avg_le
    hzeta hroom hfield basis hr g a lambda
  have hlocal := newLC_lineLocalCorrection_eventProb_avg_le_composedPolynomial
    hc hzeta hroom hfield basis g a lambda
  have hpoly := newLC_linePolynomial_eventProb_avg_le_reject_avg
    hroom hfield basis zeta hr f g a
  have hdis := newLC_lineCorrection_homogeneousDisagreement_avg_le_reject_avg
    hroom basis zeta hr f g a
  have hpoly' : Probability.avg (fun b : Fin m → F =>
      Probability.eventProb (fun w : Fin c × Fin m1 → F =>
        newLDTLineCorrection basis g (a, b) w ≠
          MvPolynomial.eval w (newLDTLinePolynomial hroom hfield basis g (a, b)))) ≤ E := by
    simpa only [R, D, E] using hpoly
  have hdis' : Probability.avg (fun bw : (Fin m → F) × (Fin c × Fin m1 → F) =>
      Probability.eventProb (fun L : HomogeneousHadamardQuery t =>
        g (a, bw.1) bw.2 (homogeneousHadamardDegreeQuery hr L) ≠
          degreeHadamardEncode
            (basis.repr (newLDTLineCorrection basis g (a, bw.1) bw.2))
            (homogeneousHadamardDegreeQuery hr L))) ≤
      2 * (3 * R + R / (1 / 20 : ℝ)) := by
    simpa only [R] using hdis
  have hlocal' : Probability.avg (fun b : Fin m → F =>
      Probability.eventProb (fun v : Fin c × Fin m1 → F =>
        standardLocalCorrectionValue (c := c) zeta
            (newLDTLineCorrection basis g (a, b)) (setMultilinearPoint m1 c lambda) v ≠
          (newLDTLineComposedPolynomial hroom hfield basis g (a, b)).eval lambda)) ≤
      (c + 1 : ℝ) * E :=
    hlocal.trans (mul_le_mul_of_nonneg_left hpoly' (by positivity))
  calc
    Probability.avg (fun b : Fin m → F =>
        Probability.eventProb (fun p : (Fin c × Fin m1 → F) × HomogeneousHadamardQuery t =>
          standardLocalCorrectionValue (K := F) (A := ZMod 2) (c := c) zeta
              (fun w => g (a, b) w (homogeneousHadamardDegreeQuery hr p.2))
              (setMultilinearPoint m1 c lambda) p.1 ≠
            degreeHadamardEncode
              (basis.repr ((newLDTLineComposedPolynomial hroom hfield basis g (a, b)).eval lambda))
              (homogeneousHadamardDegreeQuery hr p.2))) ≤
        Probability.avg (fun b : Fin m → F =>
          Probability.eventProb (fun v : Fin c × Fin m1 → F =>
            standardLocalCorrectionValue (c := c) zeta
                (newLDTLineCorrection basis g (a, b)) (setMultilinearPoint m1 c lambda) v ≠
              (newLDTLineComposedPolynomial hroom hfield basis g (a, b)).eval lambda)) +
          (c + 1 : ℝ) * Probability.avg (fun bw : (Fin m → F) × (Fin c × Fin m1 → F) =>
            Probability.eventProb (fun L : HomogeneousHadamardQuery t =>
              g (a, bw.1) bw.2 (homogeneousHadamardDegreeQuery hr L) ≠
                degreeHadamardEncode
                  (basis.repr (newLDTLineCorrection basis g (a, bw.1) bw.2))
                  (homogeneousHadamardDegreeQuery hr L))) := hreceived
    _ ≤ (c + 1 : ℝ) * E + (c + 1 : ℝ) * (2 * (3 * R + R / (1 / 20 : ℝ))) :=
      add_le_add hlocal' (mul_le_mul_of_nonneg_left hdis' (by positivity))

/-- The mismatch between the local correction of the received line tables and the received word
`f` is the third part of `weightedNewLCReject`, so its probability is at most the NewLC rejection
probability. -/
theorem weightedNewLC_receivedLocalCorrection_eventProb_le_reject
    {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F) (hr : 1 ≤ r)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (a : Fin m → F) (L : HomogeneousHadamardQuery t) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    letI : Fintype (WeightedNewLCTestSample (F := F) m m1 c t r) :=
      weightedNewLCTestSampleFintype m m1 c t r
    Probability.eventProb (fun s : WeightedNewLCTestSample (F := F) m m1 c t r =>
      standardLocalCorrectionValue (K := F) (A := ZMod 2) (c := c) zeta
          (fun w => g (a, s.b) w (homogeneousHadamardDegreeQuery hr L))
          (setMultilinearPoint m1 c s.lambda) s.v ≠
        f (fun i => a i + s.lambda * s.b i)
          (homogeneousHadamardDegreeQuery hr L)) ≤
      Probability.eventProb (weightedNewLCReject (c := c) basis zeta hr f g a L) := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : Fintype (WeightedNewLCTestSample (F := F) m m1 c t r) :=
    weightedNewLCTestSampleFintype m m1 c t r
  apply Probability.eventProb_mono
  intro s hs
  exact Or.inr (Or.inr hs)

end

end
end PCP.ABSSW
