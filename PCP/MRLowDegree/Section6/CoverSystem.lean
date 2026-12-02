import PCP.LDT.SubspaceListDecoding
import PCP.MRLowDegree.SpacePoint.Decoding.Boundary

/-!
# The plane-point sampler as a `SubspaceLDTSystem`

This file defines `planePointSubspaceLDTSystem`, which presents data on the plane-point sample
space `PCP.MRLowDegree.PlowDimPlanePointSample K F m` of Moshkovitz–Raz, *Sub-constant error low
degree test of almost-linear size*, as the abstract structure `PCP.SubspaceLDTSystem F m` used
by the §6.1 list-decoding theorem `PCP.subspaceLDT_listDecoding_of_decoding`.  The sampled
point, the local value and the explanation relation are arguments, together with the
requirement that an explaining polynomial matches the local value at the sampled point.
-/

namespace PCP.MRLowDegree
section

open DHK

noncomputable section

variable {K F : Type} [Field K] [Fintype K] [Field F] [Fintype F] [DecidableEq F]
  [Algebra K F] {m d0 : ℕ}

/-- The `SubspaceLDTSystem F m` with sample space `PlowDimPlanePointSample K F m`, sampled
point `pt ω`, local value `localVal ω`, and explanation relation `subExpl Q ω` ("`Q` explains
the subspace of `ω`").  The hypothesis `hpt` says that an explaining polynomial `Q` takes the
local value at the sampled point. -/
def planePointSubspaceLDTSystem
    [Fintype (PCP.MRLowDegree.PlowDimPlanePointSample K F m)]
    [Nonempty (PCP.MRLowDegree.PlowDimPlanePointSample K F m)]
    (pt : PCP.MRLowDegree.PlowDimPlanePointSample K F m → (Fin m → F))
    (localVal : PCP.MRLowDegree.PlowDimPlanePointSample K F m → F)
    (subExpl : MvPolynomial (Fin m) F → PCP.MRLowDegree.PlowDimPlanePointSample K F m → Prop)
    [∀ Q, DecidablePred (subExpl Q)]
    (hpt : ∀ Q ω, subExpl Q ω → MvPolynomial.eval (pt ω) Q = localVal ω) :
    PCP.SubspaceLDTSystem F m where
  Ω := PCP.MRLowDegree.PlowDimPlanePointSample K F m
  pt := pt
  localVal := localVal
  subExplains := subExpl
  subExplains_pt := hpt

end

end
end PCP.MRLowDegree
