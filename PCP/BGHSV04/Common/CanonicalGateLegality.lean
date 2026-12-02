import PCP.BGHSV04.Common.UniformCarrier

namespace PCP.BGHSV04.TwoIndex
namespace FanoutCircuit

open Classical
open PCP.MRLowDegree
open PCP.BGHSV04
open PCP.BGHSV04.TwoIndex.FanoutRoute

noncomputable section

set_option maxHeartbeats 1200000 in
theorem canonicalFullGateTable_legal_of_satisfying_assignment
    {nNodes nVars : ℕ} (C : Circuit nNodes nVars)
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F]
    (hN : 5 ≤ RouteDimension C)
    (σ : Fin nVars → Bool)
    (houtput : (fanoutCircuit C).eval σ (fanoutCircuit C).output = true) :
    structuredCktSatLegal (m := 1) (by decide) (by omega) (by omega)
      (paddedFourGateRule (F := F)) (canonicalFullGateTable C hN)
      (fullAssignmentTableBlock C σ hN (canonicalFullEdge C hN)) := by
  rcases canonicalFullRoute_spec C hN with ⟨hdisj, hsource, hzero, hlegal⟩
  intro i v
  have hzero' := hlegal σ houtput i v
  by_cases hgood : paddedFourGateLegal (canonicalFullGateTable C hN i v)
      (fullAssignmentTableBlock C σ hN (canonicalFullEdge C hN) i v)
      (fullAssignmentTableBlock C σ hN (canonicalFullEdge C hN)
        (wrappedDeBruijnLayerSuccessor (by omega) i) v)
      (fullAssignmentTableBlock C σ hN (canonicalFullEdge C hN)
        (wrappedDeBruijnLayerSuccessor (by omega) i)
        (wrappedDeBruijnNeighborOne (by omega) i.1 v))
  · simp [paddedFourGateRule, hgood]
  · exfalso
    have hbad : (1 : ZMod 2) = 0 := by
      simpa [paddedFourGateRule, hgood] using hzero'
    exact one_ne_zero hbad

end
end FanoutCircuit
end PCP.BGHSV04.TwoIndex
