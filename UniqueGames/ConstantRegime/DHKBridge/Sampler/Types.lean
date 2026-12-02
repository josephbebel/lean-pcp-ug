import UniqueGames.ConstantRegime.DHKBridge.Sampler.Concrete

/-!
# Shared supported-sampler types (note 5 §1)

This file isolates the small **definitional** supported-sampler reassembly types
`Zeta`, `XTriple`, `withZeta`, `zetaOf` that are reused by both

* the forced-core MR transfer `UniqueGames/ConstantRegime/DHKBridge/Sampler/MRFromPlowDim.lean`, and
* the unconditional two-plane route `UniqueGames/ConstantRegime/DHKBridge/Sampler/HadLintestTwoPlane.lean`.

They are kept in their original namespace `DHKBridge.SupportedMRFromPlowDim`, so every existing
reference (`open DHKBridge.SupportedMRFromPlowDim (Zeta XTriple withZeta zetaOf)`) is unchanged.

Splitting them out means the unconditional two-plane route no longer needs to import
`SupportedMRFromPlowDim.lean` (which carries the single PlowDim sampler-geometry `sorry`), so the
unconditional route's import closure is `sorry`-free.

All declarations here are pure definitions; moving them is justified by definitional equality.
-/

namespace UniqueGames.ConstantRegime
namespace SupportedMRFromPlowDim

open PCP.DHK
open UniqueGames.ConstantRegime.ConcreteSupportedSampler

noncomputable section

variable {ι F Constraint : Type*} [Field F] {m : ℕ}

/-! ## The preliminary-randomness type `Ξ` and the marginal three-point type `X` -/

/-- The preliminary randomness `ζ = (β, γ, init)` (note 4 §1: it determines the
forced span `T_ζ`). -/
abbrev Zeta (ι F Constraint : Type*) := (ι → F) × (ι → F) × (Constraint → F)

/-- The three fresh ambient points `(x₁, x₂, x₃)`, the part sampled
independently of `ζ` (note 4 §1). -/
abbrev XTriple (F : Type*) (m : ℕ) [Field F] :=
  HadLintest.HadAmbient F m × HadLintest.HadAmbient F m × HadLintest.HadAmbient F m

/-- Reassemble a full supported sample from `ζ = (β, γ, init)` and a fresh triple. -/
def withZeta (ζ : Zeta ι F Constraint) (p : XTriple F m) :
    SupportedQFSample ι F Constraint m :=
  ⟨ζ.1, ζ.2.1, ζ.2.2, p.1, p.2.1, p.2.2⟩

/-- The preliminary-randomness projection of a supported sample. -/
def zetaOf (R : SupportedQFSample ι F Constraint m) : Zeta ι F Constraint :=
  (R.beta, R.gamma, R.init)

end

end SupportedMRFromPlowDim
end UniqueGames.ConstantRegime
