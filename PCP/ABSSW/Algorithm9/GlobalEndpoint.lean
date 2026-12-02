import PCP.ABSSW.Algorithm9.GlobalProbability
import PCP.ABSSW.Algorithm10.Endpoint

/-!
# Appendix E: perfect completeness on the shared tape

This file proves perfect completeness of Algorithm 9 on its shared random tape for the honest
Algorithm 10 tables `appendixEAlgorithm10GraphHonestTables` built from a proper 3-colouring of
the input graph, by applying the completeness theorem for the separate pair and special samples
(`appendixEAlgorithm10GraphHonestTables_reject_honest_not`) to the projections of the tape.
-/

namespace PCP.ABSSW
section

noncomputable section

variable {F : Type*} [Field F] [DecidableEq F]

/-- Perfect completeness of Algorithm 9: for a graph `G` with a proper 3-colouring `C`, embedded
in `H^m` by `E`, the honest Algorithm 10 tables are rejected on no sample of the shared tape,
provided `5 |H| m ≤ D < m1^c` and `ω` is a primitive `(c + 1)`-th root of unity with `ω³ = 1`,
`ω ≠ 1` (so `c = 2`). -/
theorem appendixEAlgorithm10GraphHonestTables_globalReject_honest_not
    {m n m1 c D t : ℕ} [Algebra (ZMod 2) F] [CharP F 2]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hc : Even c)
    {omega : F} (hzeta : IsPrimitiveRoot omega (c + 1))
    (hm1 : 2 ≤ m1) (hD : D < m1 ^ c)
    (H : Finset F) (hH : H.Nonempty) (hm : 0 < m)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (E : Fin n ↪ (Fin m → H)) (C : G.Coloring (Fin 3))
    (homega : omega ^ 3 = 1) (hone : omega ≠ 1)
    (hbudget : 5 * H.card * m ≤ D)
    (s : AppendixEAlgorithm9GlobalSample (F := F) m m1 c t) :
    ¬ appendixEAlgorithm9GlobalReject basis omega H
      (section7EdgeIndicator H G E)
      (appendixEAlgorithm10GraphHonestTables H hH basis hm1 hD hm G E omega C
        hbudget) s := by
  have h := appendixEAlgorithm10GraphHonestTables_reject_honest_not
    (F := F) basis hc hzeta hm1 hD H hH hm G E C homega hone hbudget
    (appendixEAlgorithm9GlobalPairSamples s)
    (appendixEAlgorithm9GlobalSpecialSample s)
  simpa [appendixEAlgorithm9GlobalReject] using h

end

end
end PCP.ABSSW
