import PCP.ABSSW.Endgame.PropernessSelection
import PCP.ABSSW.Endgame.ValiditySelection
import Probability.Events.BudgetTail

/-!
# A common shift for the two ZERO calls of corrected Algorithm 8

The validity and properness self-correction estimates use the same uniform space of shifts.
Adding their average bounds gives a common shift with small combined error and a density
bound for shifts that meet any positive combined budget.
-/

namespace PCP.ABSSW

noncomputable section

local instance (t r : ℕ) : Fintype (DegreeHadamardQuery t r) :=
  degreeHadamardQueryFintype t r

local instance (t r : ℕ) : Nonempty (DegreeHadamardQuery t r) := ⟨0⟩

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
variable {m m1 c t : ℕ}

local instance : Fintype Fˣ := Fintype.ofFinite _

local instance (n m1 c t : ℕ) :
    Fintype (WeightedNewLCTestSample (F := F) n m1 c t 1) :=
  weightedNewLCTestSampleFintype n m1 c t 1

local instance (n m1 c t : ℕ) : Fintype (zeroGridSample (F := F) n m1 c t 1) := by
  dsimp [zeroGridSample]
  infer_instance

variable (D : Algorithm8CorrectedOracleData (F := F) m m1 c t)
variable (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
variable (chi : MvPolynomial (Fin m) F) (chiPrime : MvPolynomial (Fin (m + m)) F)

/-- The sum of the Line-4 distance and the validity ZERO rejection mass at a fixed shift. -/
def Algorithm8CorrectedOracleData.validityShiftError (R : DegreeHadamardQuery t 3) : ℝ :=
  algorithm8ValidityReceivedDistance basis D.receivedChi chi R +
    algorithm8ValidityZeroRejectMass H basis zeta D.receivedChi R
      D.valCertificate D.valCertificateLines

/-- The sum of the Line-5 distance and the properness ZERO rejection mass at a fixed shift. -/
def Algorithm8CorrectedOracleData.propernessShiftError (R : DegreeHadamardQuery t 3) : ℝ :=
  algorithm8PropernessReceivedDistance basis D.edgeIndicator chiPrime D.colorDifference R +
    algorithm8PropernessZeroRejectMass H basis zeta D.edgeIndicator D.colorDifference R
      D.propernessCertificate D.propernessCertificateLines

variable {A A' : ℝ}
variable (hclose : Probability.eventProb
    (fun p : (Fin m → F) × DegreeHadamardQuery t 3 =>
      D.receivedChi p.1 p.2 ≠ degreeHadamardEncode (basis.repr (MvPolynomial.eval p.1 chi)) p.2) ≤ A)
variable (hclosePrime : Probability.eventProb
    (fun p : (Fin (m + m) → F) × DegreeHadamardQuery t 3 =>
      D.colorDifference p.1 p.2 ≠
        degreeHadamardEncode (basis.repr (MvPolynomial.eval p.1 chiPrime)) p.2) ≤ A')
variable (hroom : c + 1 < Fintype.card F)

include hclose hclosePrime hroom in
/-- The mean combined cost of the two ZERO calls at a common shift is bounded by twice the sum
of the two received-table errors and the global rejection rate. -/
theorem Algorithm8CorrectedOracleData.avg_sharedShiftError_le :
    Probability.avg (fun R =>
      D.validityShiftError H basis zeta chi R + D.propernessShiftError H basis zeta chiPrime R) ≤
      (2 * A + D.finiteGlobalRate H basis zeta) + (2 * A' + D.finiteGlobalRate H basis zeta) := by
  have hvalid := algorithm8Corrected_validityAverageZeroBound_of_finiteGlobalRate H basis zeta D
    (D.validityZeroMarginal_of_global hroom H basis zeta)
  have hproper := algorithm8Corrected_propernessAverageZeroBound_of_finiteGlobalRate H basis zeta D
    (D.propernessZeroMarginal_of_global hroom H basis zeta)
  unfold Algorithm8CorrectedOracleData.validityZeroMarginalAtRate at hvalid
  unfold Algorithm8CorrectedOracleData.propernessZeroMarginalAtRate at hproper
  have hd := algorithm8ValidityReceivedDistance_avg_le_two basis D.receivedChi chi hclose
  have hd' := algorithm8PropernessReceivedDistance_avg_le_two basis D.edgeIndicator chiPrime
    D.colorDifference hclosePrime
  rw [Probability.avg_add]
  apply add_le_add
  · unfold Algorithm8CorrectedOracleData.validityShiftError
    rw [Probability.avg_add]
    exact add_le_add hd hvalid
  · unfold Algorithm8CorrectedOracleData.propernessShiftError
    rw [Probability.avg_add]
    exact add_le_add hd' hproper

include hclose hclosePrime hroom in
/-- Both ZERO calls can use a single shift with combined cost bounded by its average budget. -/
theorem Algorithm8CorrectedOracleData.exists_sharedShift :
    ∃ R, D.validityShiftError H basis zeta chi R + D.propernessShiftError H basis zeta chiPrime R ≤
      (2 * A + D.finiteGlobalRate H basis zeta) + (2 * A' + D.finiteGlobalRate H basis zeta) :=
  Probability.exists_le_of_avg_le _ (D.avg_sharedShiftError_le H basis zeta chi chiPrime
    hclose hclosePrime hroom)

include hclose hclosePrime hroom in
/-- A lower bound on the density of shifts where the combined cost fits a positive budget. -/
theorem Algorithm8CorrectedOracleData.one_sub_div_le_eventProb_sharedShift {B : ℝ} (hB : 0 < B) :
    1 - ((2 * A + D.finiteGlobalRate H basis zeta) +
      (2 * A' + D.finiteGlobalRate H basis zeta)) / B ≤
      Probability.eventProb (fun R =>
        D.validityShiftError H basis zeta chi R + D.propernessShiftError H basis zeta chiPrime R ≤
          B) := by
  apply Probability.one_sub_div_le_eventProb_le _ _ hB
    (D.avg_sharedShiftError_le H basis zeta chi chiPrime hclose hclosePrime hroom)
  intro R
  unfold Algorithm8CorrectedOracleData.validityShiftError
    Algorithm8CorrectedOracleData.propernessShiftError
  apply add_nonneg <;> apply add_nonneg <;> exact Probability.eventProb_nonneg _

end

end PCP.ABSSW
