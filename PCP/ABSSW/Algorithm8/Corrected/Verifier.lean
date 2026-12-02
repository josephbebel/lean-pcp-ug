import PCP.ABSSW.Algorithm8.Corrected.RecoveryAssembly

/-!
# Oracle data of the corrected Algorithm 8 verifier

This file bundles the edge-indicator polynomial and the eight proof tables read by corrected
Algorithm 8 into one structure, `Algorithm8CorrectedOracleData`, and defines its global rejection
event and global rejection probability `globalRate`. The structure holds data only; it assumes
nothing about acceptance or proximity.
-/

namespace PCP.ABSSW
section

noncomputable section

variable {F : Type*} [Field F]

/-- The input polynomial and proof tables of corrected Algorithm 8 (the barycentric low-degree
test in place of the root-of-unity syntax check): the edge indicator of the graph, the received
colouring table with its line tables, the `M_Val` certificate, the colour-difference table and the
`M_Prop` certificate, each with its line tables. -/
structure Algorithm8CorrectedOracleData (m m1 c t : ℕ) [Algebra (ZMod 2) F] where
  edgeIndicator : MvPolynomial (Fin (m + m)) F
  receivedChi : (Fin m → F) → DegreeHadamardQuery t 3 → ZMod 2
  chiLines : ((Fin m → F) × (Fin m → F)) →
    (Fin c × Fin m1 → F) → DegreeHadamardQuery t 3 → ZMod 2
  valCertificate : (Fin (m + m) → F) → DegreeHadamardQuery t 1 → ZMod 2
  valCertificateLines : ((Fin (m + m) → F) × (Fin (m + m) → F)) →
    (Fin c × Fin m1 → F) → DegreeHadamardQuery t 1 → ZMod 2
  colorDifference : (Fin (m + m) → F) → DegreeHadamardQuery t 3 → ZMod 2
  colorDifferenceLines : ((Fin (m + m) → F) × (Fin (m + m) → F)) →
    (Fin c × Fin m1 → F) → DegreeHadamardQuery t 3 → ZMod 2
  propernessCertificate :
    (Fin ((m + m) + (m + m)) → F) → DegreeHadamardQuery t 1 → ZMod 2
  propernessCertificateLines :
    ((Fin ((m + m) + (m + m)) → F) × (Fin ((m + m) + (m + m)) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t 1 → ZMod 2

/-- The rejection event of corrected Algorithm 8 for the data `D`. The word given to the
properness ZERO test (Line 5) is the self-corrected oracle `algorithm8PropernessReceivedOracle`
built from `D.colorDifference`, not a separate proof table. -/
def Algorithm8CorrectedOracleData.globalRejectEvent
    {m m1 c t : ℕ} [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F)
    (zeta : F) (D : Algorithm8CorrectedOracleData (F := F) m m1 c t) :
    Algorithm8Sample (F := F) m m1 c t → Prop :=
  algorithm8CorrectedGlobalRejectEvent H basis zeta D.receivedChi D.chiLines
    D.valCertificate D.valCertificateLines D.colorDifference D.colorDifferenceLines
    D.propernessCertificate D.propernessCertificateLines
    (fun R => algorithm8PropernessReceivedOracle basis D.edgeIndicator D.colorDifference R)

/-- The global rejection probability `G` of corrected Algorithm 8 on the data `D`, the quantity
in terms of which the Section 7 soundness argument is stated. -/
noncomputable def Algorithm8CorrectedOracleData.globalRate
    {m m1 c t : ℕ} [Algebra (ZMod 2) F]
    [Fintype (Algorithm8Sample (F := F) m m1 c t)]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F)
    (zeta : F) (D : Algorithm8CorrectedOracleData (F := F) m m1 c t) : ℝ :=
  Probability.eventProb (D.globalRejectEvent H basis zeta)

end

end
end PCP.ABSSW
