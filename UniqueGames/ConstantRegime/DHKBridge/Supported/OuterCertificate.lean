import UniqueGames.ConstantRegime.DHKBridge.Supported.Semantics

/-!
# The affine-projection outer instance as an `InitialVerifierCertificate` (note §4.1, §5)

For a binary affine-projection outer instance `G : AffineProjectionOuter 2 D`, the DHK quadratic
system `systemOfOuter G` (SupportedSemantics §II.2) is turned into the concrete DHK
`InitialVerifierCertificate` consumed by the supported sampler, by the existing general bridge
`ExternalIngredients.QuadraticConstraintSystem.toInitialVerifierCertificate`.

The point of this file is the **definitional proof-vector** (note §4.1): we take
`Proof := outerCoord G → ZMod 2` and `proofVector := id`. This makes the supported route's witness
seam `hwit` — `∃ π, proofVector π = (fun k => gvec coord g (Sum.inl k))` — hold by `⟨_, rfl⟩`, since
`proofVector` is the identity. The reusable fact is `supportedOuterCertificate_proofVector`.

No `axiom`, no `sorry`.
-/

namespace UniqueGames.ConstantRegime
namespace SupportedOuterCertificate

open PCP.DHK
open ConstantRegime.SupportedSemantics

noncomputable section

local instance instFactNatPrimeTwo_supportedOuterCertificate : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_supportedOuterCertificate : NeZero 2 :=
  ⟨by decide⟩

variable {D : ℕ}
variable (G : AffineProjectionOuter 2 D)
variable [DecidableEq G.U] [DecidableEq G.V]

/--
The DHK `InitialVerifierCertificate` of the binary affine-projection outer instance `G`.

* `Coord = outerCoord G`, `K = ZMod 2`, `Constraint = outerConstraintIndex G`.
* `Instance = Unit` (the system does not depend on an instance), `Proof = outerCoord G → ZMod 2`.
* `proofVector := id`, `validProof := fun _ π => (systemOfOuter G).validVector π`.

`validProof` and `validVector (proofVector ·)` coincide by `Iff.rfl` because `proofVector` is the
identity, so the bridge's `hvalid_iff` is `Iff.rfl`. -/
def supportedOuterCertificate :
    ExternalIngredients.InitialVerifierCertificate
      (outerCoord G) (ZMod 2) (outerConstraintIndex G → ZMod 2) Unit
      (outerCoord G → ZMod 2) :=
  ExternalIngredients.QuadraticConstraintSystem.toInitialVerifierCertificate
    (system := fun _ : Unit => systemOfOuter G)
    (validProof := fun _ π => (systemOfOuter G).validVector π)
    (proofVector := id)
    (hvalid_iff := fun {_ _} => Iff.rfl)

@[simp]
theorem supportedOuterCertificate_proofVector :
    (supportedOuterCertificate G).proofVector = id := rfl

end

end SupportedOuterCertificate
end UniqueGames.ConstantRegime
