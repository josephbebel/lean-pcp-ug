import ForMathlib.Combinatorics.FiberFunctions

/-!
# Prescribed fibres in the multislice

The multinomial counting and fibre decomposition lemmas live in the generic
finite-function library. This import re-exports them for existing slice proofs.
-/

namespace Slice.FKN

export ForMathlib (FiberFun instFintypeFiberFun fiberFun_disjoint fiberFun_mem peelOff_fiber_card
  extendFun extendFun_of_mem extendFun_of_not_mem extendFun_restrict extendFun_fiber_a
  extendFun_fiber_of_mem restrictFiber peelSetType peelMap peelMap_bijective sum_fiberFun_peel
  card_fiberFun)

end Slice.FKN
