import PCP.MRTwoQuery.Section18.InnerRMHad.Basic
import PCP.MRTwoQuery.Section18.InnerRMHad.Associated
import PCP.MRTwoQuery.Section18.InnerRMHad.AssociatedTwoDegree
import PCP.MRTwoQuery.Section18.InnerRMHad.TransportCore
import PCP.MRTwoQuery.Section18.InnerRMHad.Transport

/-!
# The RM ◇ Had inner domain for §18

This module collects the lemmas about the inner `FunctionDomain`
`ReadingSoundnessConcrete.concreteRMHadDomain` (point space `𝔽^w × 𝕃^τ`, value space `𝕃`,
Reed-Muller ◇ Hadamard codewords) that are used to build a `Section18Geometry` over it, for
the composition of §18 of Moshkovitz–Raz, "Two Query PCP with Sub-Constant Error".  The
soundness constant bound `inner_soundnessConstant_le` is a field of `Section18Geometry` and is
not proved in these modules.

The content lives in the imported modules: `InnerRMHad.Basic` (basic definitions),
`InnerRMHad.Associated` and `InnerRMHad.AssociatedTwoDegree` (associated Hadamard transport,
single- and two-degree), and `InnerRMHad.TransportCore` and `InnerRMHad.Transport` (transport
consistency and the satisfaction lemmas).
-/
