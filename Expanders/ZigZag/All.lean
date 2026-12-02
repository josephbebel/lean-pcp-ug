import Expanders.ZigZag.Base.AffinePlane
import Expanders.ZigZag.Base.AffinePlaneConn
import Expanders.ZigZag.Base.Concrete
import Expanders.ZigZag.Base.Graph
import Expanders.ZigZag.Base.Iteration
import Expanders.ZigZag.Basic
import Expanders.ZigZag.Connectivity
import Expanders.ZigZag.Construction
import Expanders.ZigZag.Dinur.EdgeExpander
import Expanders.ZigZag.Dinur.ExpanderSupply
import Expanders.ZigZag.Dinur.PerronSign
import Expanders.ZigZag.Dinur.PerronTop
import Expanders.ZigZag.Dinur.SignedEigenvalue
import Expanders.ZigZag.Dinur.Spectral
import Expanders.ZigZag.Dinur.Supply
import Expanders.ZigZag.Family
import Expanders.ZigZag.Product
import Expanders.ZigZag.Recurrence
import Expanders.ZigZag.Regularize
import Expanders.ZigZag.SizePadding
import Expanders.ZigZag.TensorGraph
import Expanders.ZigZag.TensorSpectral

/-!
# Expanders: the Reingold–Vadhan–Wigderson zig-zag construction

Imports every module of the `Expanders.ZigZag` component, which formalizes the zig-zag product of
Reingold, Vadhan and Wigderson ("Entropy waves, the zig-zag graph product, and new constant-degree
expanders") and its eigenvalue bound, the expander recursion built from it, and the conversion of
its spectral expanders into the constant-degree edge expanders of Dinur's PCP theorem (Dinur, "The
PCP theorem by gap amplification", J. ACM 2007).  The main result is
`Expanders.ZigZag.exists_edgeExpanderSupply`: Dinur's edge-expander supply exists unconditionally,
with an explicit affine-plane base graph over `ZMod 2503`.
-/
