import PCP.BGHSV04.Fanout.Padding

/-!
# The route dimension of a circuit

`RouteDimension C` is the number of bits needed to name an expanded node of `C`: the ceiling
logarithm `⌈log₂ |ExpandedNode C|⌉`. It is the dimension `N` of the wrapped de Bruijn graph on
which the fan-out circuit of `C` is routed.
-/

namespace PCP.BGHSV04.TwoIndex
namespace FanoutRoute

open FanoutCircuit

/-- The route dimension `⌈log₂ |ExpandedNode C|⌉` of `C`. -/
abbrev RouteDimension {nNodes nVars : ℕ} (C : Circuit nNodes nVars) :=
  Nat.clog 2 (Fintype.card (ExpandedNode C))

end FanoutRoute
end PCP.BGHSV04.TwoIndex
