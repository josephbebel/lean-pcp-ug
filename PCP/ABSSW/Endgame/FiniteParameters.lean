import PCP.ABSSW.Algorithm8.Corrected.Verifier

/-!
# Corrected Algorithm 8: finite soundness parameters

The scalar rejection rate and the numerical margin conditions in the corrected soundness theorem
for Section 7's Algorithm 8 (ABSSW, ECCC TR26-134). `finiteGlobalRate` fixes the canonical
`Fintype` instance on Algorithm 8's sample space, so statements using it need no instance
argument.
-/

namespace PCP.ABSSW
section

noncomputable section

variable {F : Type*} [Field F]

/-- The rejection probability of corrected Algorithm 8 on the oracle `D`, computed with the
canonical `Fintype` instance `algorithm8SampleFintype` on its sample space. -/
@[irreducible] noncomputable def Algorithm8CorrectedOracleData.finiteGlobalRate
    {m m1 c t : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (D : Algorithm8CorrectedOracleData (F := F) m m1 c t) : ℝ :=
  letI : Fintype (Algorithm8Sample (F := F) m m1 c t) :=
    algorithm8SampleFintype m m1 c t
  D.globalRate H basis zeta

/-- The corrected finite global rejection rate is nonnegative. -/
theorem Algorithm8CorrectedOracleData.finiteGlobalRate_nonneg
    {m m1 c t : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (D : Algorithm8CorrectedOracleData (F := F) m m1 c t) :
    0 ≤ D.finiteGlobalRate H basis zeta := by
  letI : Fintype (Algorithm8Sample (F := F) m m1 c t) :=
    algorithm8SampleFintype m m1 c t
  rw [Algorithm8CorrectedOracleData.finiteGlobalRate,
    Algorithm8CorrectedOracleData.globalRate]
  exact Probability.eventProb_nonneg _

/-- The common fixed-shift budget `S = 2 A + G` from Equations (17) and
(18). -/
def algorithm8CorrectedFiniteEndgameBudget [Fintype F] (c : ℕ) (G : ℝ) : ℝ :=
  let rho : ℝ := ((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)
  let M := newLDTTheorem41Budget c rho G
  2 * (G + G / (1 / 20 : ℝ) + 4 * M) + G

/-- The numerical conditions used by corrected Claim 7.3 and the two applications of ZERO
soundness: with `rho = (|F| - (c + 1)) / |F|`, `M = newLDTTheorem41Budget c rho G`,
`A = G + 20 G + 4 M` and `S = 2 A + G`, it asserts `4 M ≤ 10⁻⁵` and four inequalities bounding
multiples of `G` and `S` (plus the fixed-point failure bound) by `1 - deg / |F|` for the
degree bounds `4cd`, `max(4cd, 12cd)·|H|` and
`max(4cd, edgeDegree + 12cd)·|H|`. -/
@[irreducible] def algorithm8CorrectedFiniteExactMargins [Fintype F]
    (c d edgeDegree : ℕ) (H : Finset F) (G : ℝ) : Prop :=
  let rho : ℝ := ((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)
  let M := newLDTTheorem41Budget c rho G
  let A := G + G / (1 / 20 : ℝ) + 4 * M
  let S := 2 * A + G
  4 * M ≤ 1 / 100000 ∧
  2 * (G + 6 * (3 * G + G / (1 / 20 : ℝ) + 4 * M)) <
    1 - ((4 * c * d : ℕ) : ℝ) / (Fintype.card F : ℝ) ∧
  2 * (S + newLCFixedPointFailureBound (F := F) c (4 * c * d) S (2 * S)) <
    1 - ((4 * c * d : ℕ) : ℝ) / (Fintype.card F : ℝ) ∧
  2 * (S + newLCFixedPointFailureBound (F := F) c (4 * c * d) S (2 * S) + 2 * S) <
    1 - ((max (4 * c * d) (12 * c * d) * H.card : ℕ) : ℝ) /
      (Fintype.card F : ℝ) ∧
  2 * (S + newLCFixedPointFailureBound (F := F) c (4 * c * d) S (2 * S) + 2 * S) <
    1 - ((max (4 * c * d) (edgeDegree + 12 * c * d) * H.card : ℕ) : ℝ) /
      (Fintype.card F : ℝ)

end

end
end PCP.ABSSW
