import PCP.ABSSW.Endgame.UniformMargins
import PCP.ABSSW.Section7.Parameters
import PCP.ABSSW.Section7.GraphCompleteness

/-!
# The Section 7 graph verifier: completeness and soundness

For the explicit characteristic-two Section 7 parameters of Amireddy–Behera–Srinivasan–Sudan–
Willumsgaard (A simple algebraic proof of the PCP theorem, ECCC TR26-134), this file constructs
the field data (grid, basis, roots of unity) and checks the field-size and degree hypotheses of
the completeness and soundness theorems for the corrected graph verifier
`section7CorrectedGraphVerifier`.
-/

namespace PCP.ABSSW
section

open PCP

noncomputable section

/-- The concrete Section 7 verifier has perfect completeness and the same positive
soundness gap for all input sizes in the Section 7 parameter range. -/
theorem section7ConcreteGraphVerifier_complete_and_sound_uniform
    (n : ℕ)
    (hnLarge : 2 ^ 2047 ≤ n) :
    let F := GaloisField 2 (section7FieldExponent 100000 n)
    letI : Fintype F := Fintype.ofFinite _
    letI : DecidableEq F := Classical.decEq _
    ∃ (H : Finset F)
      (basis : Module.Basis (Fin (section7FieldExponent 100000 n)) (ZMod 2) F)
      (zeta omega : F)
      (hn : n ≤ H.card ^ section7Dimension n),
      H.card = section7GridCard n ∧ IsPrimitiveRoot zeta 7 ∧
        omega ^ 3 = 1 ∧ omega ≠ 1 ∧
        (letI : Fintype (Algorithm8Sample (F := F)
            (section7Dimension n)
            (section7M1 (5 * section7GridCard n * section7Dimension n))
            6 (section7FieldExponent 100000 n)) :=
              algorithm8SampleFintype _ _ _ _;
          (section7CorrectedGraphVerifier
            (m := section7Dimension n)
            (m1 := section7M1 (5 * section7GridCard n * section7Dimension n))
            (c := 6) (t := section7FieldExponent 100000 n)
            H basis zeta hn).CompletenessOne) ∧
        (letI : Fintype (Algorithm8Sample (F := F)
            (section7Dimension n)
            (section7M1 (5 * section7GridCard n * section7Dimension n))
            6 (section7FieldExponent 100000 n)) :=
              algorithm8SampleFintype _ _ _ _;
          (section7CorrectedGraphVerifier
            (m := section7Dimension n)
            (m1 := section7M1 (5 * section7GridCard n * section7Dimension n))
            (c := 6) (t := section7FieldExponent 100000 n)
            H basis zeta hn).Soundness
              (1 - section7SoundnessGap)) := by
  classical
  let F := GaloisField 2 (section7FieldExponent 100000 n)
  let : Fintype F := Fintype.ofFinite _
  let : DecidableEq F := Classical.decEq _
  let m := section7Dimension n
  let D := 5 * section7GridCard n * m
  let m1 := section7M1 D
  let t := section7FieldExponent 100000 n
  have hlarge : 5 ^ 6 ≤ D := by
    simpa only [D, m] using section7_radixLowerBound_of_inputLarge n hnLarge
  obtain ⟨H, basis, zeta, omega, hH, hzeta, homega, hone⟩ :=
    exists_section7ConcreteFieldMaterial 100000 n (by omega)
  have hFcard : Fintype.card F = 2 ^ t := by
    simpa only [F, t] using section7_concreteField_card n
  have hHpos : 1 ≤ H.card := by
    rw [hH]
    unfold section7GridCard
    exact Nat.one_le_two_pow
  have hroom : 6 + 1 < Fintype.card F := by
    have h := (section7_fieldRoomBounds n).1
    simpa only [hFcard] using h
  have hfield : 100000 * (6 + 1) ^ 3 ≤ Fintype.card F := by
    have h := (section7_fieldRoomBounds n).2
    simpa only [hFcard] using h
  have hm1 : 6 ≤ m1 := by
    apply section7_six_le_m1_of_fivePow_le D
    simpa only [D, m] using hlarge
  have hd : (m1 - 1) ^ 6 ≤ D := section7_m1_pred_pow_le D
  have hDlt : D < m1 ^ 6 := section7_lt_m1_pow D
  have htabfield : 100000 * (4 * 6 * D + 1) ^ 3 ≤ Fintype.card F := by
    rw [hFcard]
    simpa only [D, m] using section7_lowDegreeTestFieldBound n
  have hdscale : D ≤ 5 * H.card * m := by
    rw [hH]
  have hedge : 2 * H.card * m ≤ D := by
    rw [hH]
    exact Nat.mul_le_mul_right m (Nat.mul_le_mul_right (section7GridCard n) (by omega))
  have hq : 48 * 6 * 5 * H.card * m +
      4 * (12 * 6 + 1) * 5 * H.card * m * H.card + 2 ≤ Fintype.card F := by
    rw [hFcard, hH]
    simpa only [m] using section7_correctedFieldGridBound n
  have hsample : Nonempty (Algorithm8Sample (F := F) m m1 6 t) :=
    algorithm8CorrectedSample_nonempty hroom
  let : Fintype Fˣ := Fintype.ofFinite _
  let : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  let : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
  let : Fintype (Algorithm8OtherSample (F := F) m m1 6 t) :=
    algorithm8OtherSampleFintype m m1 6 t
  let : Fintype (NewLDTTestSample (F := F) m m1 6 t 3) :=
    newLDTTestSampleFintype m m1 6 t 3
  let : Fintype (NewLDTTestSample (F := F) (m + m) m1 6 t 1) :=
    newLDTTestSampleFintype (m + m) m1 6 t 1
  let : Fintype (NewLDTTestSample (F := F) (m + m) m1 6 t 3) :=
    newLDTTestSampleFintype (m + m) m1 6 t 3
  let : Fintype (NewLDTTestSample (F := F) ((m + m) + (m + m)) m1 6 t 1) :=
    newLDTTestSampleFintype ((m + m) + (m + m)) m1 6 t 1
  let : Fintype (WeightedNewLCTestSample (F := F) (m + m) m1 6 t 1) :=
    weightedNewLCTestSampleFintype (m + m) m1 6 t 1
  let : Fintype (WeightedNewLCTestSample (F := F) ((m + m) + (m + m)) m1 6 t 1) :=
    weightedNewLCTestSampleFintype ((m + m) + (m + m)) m1 6 t 1
  let : Fintype (zeroGridSample (F := F) m m1 6 t 1) := by
    dsimp [zeroGridSample]
    infer_instance
  let : Fintype (zeroGridSample (F := F) (m + m) m1 6 t 1) := by
    dsimp [zeroGridSample]
    infer_instance
  let : Fintype (Algorithm8ChiLDTResidual (F := F) m m1 6 t) :=
    by infer_instance
  let : Fintype (Algorithm8ValLDTResidual (F := F) m m1 6 t) :=
    by infer_instance
  let : Fintype (Algorithm8ColorLDTResidual (F := F) m m1 6 t) :=
    by infer_instance
  let : Fintype (Algorithm8ProperLDTResidual (F := F) m m1 6 t) :=
    by infer_instance
  let : Fintype (Algorithm8Line8Residual (F := F) m m1 6 t) :=
    by infer_instance
  let : Nonempty (Algorithm8ChiLDTResidual (F := F) m m1 6 t) :=
    ⟨(algorithm8ChiLDTReindex m m1 6 t (Classical.choice hsample)).2⟩
  let : Nonempty (Algorithm8ValLDTResidual (F := F) m m1 6 t) :=
    ⟨(algorithm8ValLDTReindex m m1 6 t (Classical.choice hsample)).2⟩
  let : Nonempty (Algorithm8ColorLDTResidual (F := F) m m1 6 t) :=
    ⟨(algorithm8ColorLDTReindex m m1 6 t (Classical.choice hsample)).2⟩
  let : Nonempty (Algorithm8ProperLDTResidual (F := F) m m1 6 t) :=
    ⟨(algorithm8ProperLDTReindex m m1 6 t (Classical.choice hsample)).2⟩
  let : Nonempty (Algorithm8Line8Residual (F := F) m m1 6 t) :=
    ⟨(algorithm8Line8Reindex m m1 6 t (Classical.choice hsample)).2⟩
  have hcapacity : n ≤ H.card ^ m := by
    simpa only [hH, m] using section7_inputCard_le_gridCard_pow_dimension n
  have hcard := algorithm8Corrected_fieldGridBound_of_section7DegreeScale
    6 D (2 * H.card * m) H.card m 5 (Fintype.card F) hdscale hedge hq
  have hsound := section7CorrectedGraphVerifier_soundness_of_margins
    (F := F) (m := m) (m1 := m1) (c := 6) (d := D) (t := t) (n := n)
    ⟨3, by omega⟩ hzeta homega hone hroom hfield H hHpos basis hcapacity
    (by norm_num) hm1 hd htabfield
    (fun _ h0 hG => algorithm8CorrectedFiniteExactMargins_of_le_section7SoundnessGap
      D (2 * H.card * m) H hcard h0 hG)
  refine ⟨H, basis, zeta, omega, hcapacity, hH, hzeta, homega, hone, ?_, ?_⟩
  · simpa only [F, m, D, m1, t] using
      (section7CorrectedGraphVerifier_completenessOne
        (F := F) (m := m) (m1 := m1) (c := 6) (D := D) (t := t) H
        (Finset.nonempty_iff_ne_empty.mpr (by
          intro hzero
          have : H.card = 0 := Finset.card_eq_zero.mpr hzero
          omega)) basis ⟨3, by omega⟩ hzeta (by omega) homega hone
        (by simpa only [hH, m] using section7_inputCard_le_gridCard_pow_dimension n)
        (by
          show 5 * H.card * m ≤ D
          rw [hH]) hDlt)
  · simpa only [F, m, D, m1, t] using hsound

/-- The concrete Section 7 verifier has a positive soundness gap. -/
theorem exists_pos_section7ConcreteGraphVerifier_complete_and_sound
    (n : ℕ)
    (hnLarge : 2 ^ 2047 ≤ n) :
    let F := GaloisField 2 (section7FieldExponent 100000 n)
    letI : Fintype F := Fintype.ofFinite _
    letI : DecidableEq F := Classical.decEq _
    ∃ (H : Finset F)
      (basis : Module.Basis (Fin (section7FieldExponent 100000 n)) (ZMod 2) F)
      (zeta omega : F) (gamma : ℝ)
      (hn : n ≤ H.card ^ section7Dimension n),
      H.card = section7GridCard n ∧ IsPrimitiveRoot zeta 7 ∧
        omega ^ 3 = 1 ∧ omega ≠ 1 ∧ 0 < gamma ∧
        (letI : Fintype (Algorithm8Sample (F := F)
            (section7Dimension n)
            (section7M1 (5 * section7GridCard n * section7Dimension n))
            6 (section7FieldExponent 100000 n)) :=
              algorithm8SampleFintype _ _ _ _;
          (section7CorrectedGraphVerifier
            (m := section7Dimension n)
            (m1 := section7M1 (5 * section7GridCard n * section7Dimension n))
            (c := 6) (t := section7FieldExponent 100000 n)
            H basis zeta hn).CompletenessOne) ∧
        (letI : Fintype (Algorithm8Sample (F := F)
            (section7Dimension n)
            (section7M1 (5 * section7GridCard n * section7Dimension n))
            6 (section7FieldExponent 100000 n)) :=
              algorithm8SampleFintype _ _ _ _;
          (section7CorrectedGraphVerifier
            (m := section7Dimension n)
            (m1 := section7M1 (5 * section7GridCard n * section7Dimension n))
            (c := 6) (t := section7FieldExponent 100000 n)
            H basis zeta hn).Soundness
              (1 - gamma)) := by
  obtain ⟨H, basis, zeta, omega, hcapacity, hH, hzeta, homega, hone, hc, hs⟩ :=
    section7ConcreteGraphVerifier_complete_and_sound_uniform n hnLarge
  exact ⟨H, basis, zeta, omega, section7SoundnessGap, hcapacity, hH, hzeta, homega, hone,
    section7SoundnessGap_pos, hc, hs⟩

end

end
end PCP.ABSSW
