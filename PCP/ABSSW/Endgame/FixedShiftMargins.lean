import PCP.ABSSW.Algorithm8.PropernessZeroSoundness

/-!
# Corrected Algorithm 8: the threshold conditions at a selected shift

Once the self-correction shifts have been selected in Section 7, the distance and rejection
probability at the selected shift are both at most a common bound `S`. The two lemmas here show
that the threshold conditions of Theorem 6.1 (ZERO soundness), stated with `S` and the local
corrector failure bound `newLCFixedPointFailureBound`, imply the same conditions with the actual
distance and rejection probability, for the validity and for the properness ZERO call. They use
only the monotonicity of `newLCFixedPointFailureBound`.
-/

namespace PCP.ABSSW
section

noncomputable section

variable {F : Type*} [Field F]

/-- Validity: if the Line-4 distance and the first ZERO rejection probability at `R` are both at
most `S`, and the two threshold inequalities hold with `S`, they hold with the actual distance and
rejection probability in place of `S` (in the form required by
`algorithm8ValidityReceivedOracle_zero_soundness`). -/
theorem algorithm8Corrected_validity_fixedShift_margins
    {m m1 c d t : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    [Fintype (DegreeHadamardQuery t 1)]
    [Fintype (zeroGridSample (F := F) m m1 c t 1)]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (receivedChi : (Fin m → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (chi : MvPolynomial (Fin m) F) (R : DegreeHadamardQuery t 3)
    (certificate : (Fin (m + m) → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (certificateLines : ((Fin (m + m) → F) × (Fin (m + m) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (S : ℝ)
    (hdistance : algorithm8ValidityReceivedDistance basis receivedChi chi R ≤ S)
    (hreject : algorithm8ValidityZeroRejectMass H basis zeta receivedChi R certificate
      certificateLines ≤ S)
    (horigin : 2 * (S + newLCFixedPointFailureBound (F := F) c (4 * c * d) S (2 * S)) <
      1 - ((4 * c * d : ℕ) : ℝ) / (Fintype.card F : ℝ))
    (hgraph : 2 * (S + newLCFixedPointFailureBound (F := F) c (4 * c * d) S (2 * S) +
      2 * S) < 1 - ((max (4 * c * d) (12 * c * d) * H.card : ℕ) : ℝ) /
        (Fintype.card F : ℝ)) :
    2 * (algorithm8ValidityZeroRejectMass H basis zeta receivedChi R certificate certificateLines +
      newLCFixedPointFailureBound (F := F) c (4 * c * d)
        (algorithm8ValidityZeroRejectMass H basis zeta receivedChi R certificate certificateLines)
        (2 * algorithm8ValidityReceivedDistance basis receivedChi chi R)) <
      1 - ((4 * c * d : ℕ) : ℝ) / (Fintype.card F : ℝ) ∧
    2 * (algorithm8ValidityZeroRejectMass H basis zeta receivedChi R certificate certificateLines +
      newLCFixedPointFailureBound (F := F) c (4 * c * d)
        (algorithm8ValidityZeroRejectMass H basis zeta receivedChi R certificate certificateLines)
        (2 * algorithm8ValidityReceivedDistance basis receivedChi chi R) +
      2 * algorithm8ValidityReceivedDistance basis receivedChi chi R) <
      1 - ((max (4 * c * d) (12 * c * d) * H.card : ℕ) : ℝ) /
        (Fintype.card F : ℝ) := by
  have hlocal : newLCFixedPointFailureBound (F := F) c (4 * c * d)
      (algorithm8ValidityZeroRejectMass H basis zeta receivedChi R certificate certificateLines)
      (2 * algorithm8ValidityReceivedDistance basis receivedChi chi R) ≤
      newLCFixedPointFailureBound (F := F) c (4 * c * d) S (2 * S) := by
    refine (newLCFixedPointFailureBound_mono c (4 * c * d)
      (2 * algorithm8ValidityReceivedDistance basis receivedChi chi R) hreject).trans ?_
    apply newLCFixedPointFailureBound_mono_delta
    linarith
  constructor <;> apply lt_of_le_of_lt _ (by assumption) <;> nlinarith

/-- Properness: if the Line-5 distance and the Line-9 ZERO rejection probability at `R` are both
at most `S`, and the two threshold inequalities hold with `S`, they hold with the actual distance
and rejection probability in place of `S` (in the form required by
`algorithm8PropernessReceivedOracle_zero_soundness`). -/
theorem algorithm8Corrected_properness_fixedShift_margins
    {m m1 c d edgeDegree t : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    [Fintype (DegreeHadamardQuery t 1)]
    [Fintype (zeroGridSample (F := F) (m + m) m1 c t 1)]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (edgeIndicator : MvPolynomial (Fin (m + m)) F)
    (chiPrime : MvPolynomial (Fin (m + m)) F)
    (receivedChiPrime : (Fin (m + m) → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (R : DegreeHadamardQuery t 3)
    (certificate : (Fin ((m + m) + (m + m)) → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (certificateLines : ((Fin ((m + m) + (m + m)) → F) ×
      (Fin ((m + m) + (m + m)) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (S : ℝ)
    (hdistance : algorithm8PropernessReceivedDistance basis edgeIndicator chiPrime receivedChiPrime R ≤ S)
    (hreject : algorithm8PropernessZeroRejectMass H basis zeta edgeIndicator receivedChiPrime R
      certificate certificateLines ≤ S)
    (horigin : 2 * (S + newLCFixedPointFailureBound (F := F) c (4 * c * d) S (2 * S)) <
      1 - ((4 * c * d : ℕ) : ℝ) / (Fintype.card F : ℝ))
    (hgraph : 2 * (S + newLCFixedPointFailureBound (F := F) c (4 * c * d) S (2 * S) +
      2 * S) < 1 - ((max (4 * c * d) (edgeDegree + 12 * c * d) * H.card : ℕ) : ℝ) /
        (Fintype.card F : ℝ)) :
    2 * (algorithm8PropernessZeroRejectMass H basis zeta edgeIndicator receivedChiPrime R
      certificate certificateLines + newLCFixedPointFailureBound (F := F) c (4 * c * d)
        (algorithm8PropernessZeroRejectMass H basis zeta edgeIndicator receivedChiPrime R
          certificate certificateLines)
        (2 * algorithm8PropernessReceivedDistance basis edgeIndicator chiPrime receivedChiPrime R)) <
      1 - ((4 * c * d : ℕ) : ℝ) / (Fintype.card F : ℝ) ∧
    2 * (algorithm8PropernessZeroRejectMass H basis zeta edgeIndicator receivedChiPrime R
      certificate certificateLines + newLCFixedPointFailureBound (F := F) c (4 * c * d)
        (algorithm8PropernessZeroRejectMass H basis zeta edgeIndicator receivedChiPrime R
          certificate certificateLines)
        (2 * algorithm8PropernessReceivedDistance basis edgeIndicator chiPrime receivedChiPrime R) +
      2 * algorithm8PropernessReceivedDistance basis edgeIndicator chiPrime receivedChiPrime R) <
      1 - ((max (4 * c * d) (edgeDegree + 12 * c * d) * H.card : ℕ) : ℝ) /
        (Fintype.card F : ℝ) := by
  have hlocal : newLCFixedPointFailureBound (F := F) c (4 * c * d)
      (algorithm8PropernessZeroRejectMass H basis zeta edgeIndicator receivedChiPrime R
        certificate certificateLines)
      (2 * algorithm8PropernessReceivedDistance basis edgeIndicator chiPrime receivedChiPrime R) ≤
      newLCFixedPointFailureBound (F := F) c (4 * c * d) S (2 * S) := by
    refine (newLCFixedPointFailureBound_mono c (4 * c * d)
      (2 * algorithm8PropernessReceivedDistance basis edgeIndicator chiPrime receivedChiPrime R)
      hreject).trans ?_
    apply newLCFixedPointFailureBound_mono_delta
    linarith
  constructor <;> apply lt_of_le_of_lt _ (by assumption) <;> nlinarith

end

end
end PCP.ABSSW
