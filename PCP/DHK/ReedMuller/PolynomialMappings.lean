import PCP.DHK.ReedMuller.BundlePolynomial

/-!
# The injective maps of the mapping claim

This file defines the injective maps of Claim 6.13 of Dinur–Harsha–Kindler (arXiv:1505.06362)
for the Reed–Muller proof functions and proves that they are injective:

* pad an `m₁`-point by zero suffix coordinates;
* anchor the product lift at `(z₀,x)`;
* select the bundled `g₃` entry by mapping `x` to `(y_{g₃},x)`.

The restriction identities along these maps are proved in
`PCP.DHK.ReedMuller.GridInterpolation`, `PCP.DHK.ReedMuller.ProductPolynomial` and
`PCP.DHK.ReedMuller.BundlePolynomial`.
-/

namespace PCP.DHK
namespace ReedMuller
namespace LDE
open Codes.ReedMuller.LDE

noncomputable section

variable {K X Y : Type*}

/-- The zero-suffix map `x ↦ (x,0)` of Claim 6.13 of Dinur–Harsha–Kindler is injective. -/
theorem padPrefixZero_injective [Zero K] (m₁ m₂ : ℕ) :
    Function.Injective (padPrefixZero (K := K) m₁ m₂) := by
  intro x y hxy
  funext i
  have hcoord := congrFun hxy (Fin.castAdd m₂ i)
  simpa [padPrefixZero] using hcoord

/-- The product-anchor map `x ↦ (z₀,x)` of Claim 6.13 of Dinur–Harsha–Kindler. -/
def productAnchorMap (z₀ : X) : X → X × X :=
  fun x => (z₀, x)

/-- The product-anchor map is injective. -/
theorem productAnchorMap_injective (z₀ : X) :
    Function.Injective (productAnchorMap z₀) := by
  intro x y hxy
  exact congrArg Prod.snd hxy

/-- The bundled-selector map `x ↦ (selected,x)` of Claim 6.13 of Dinur–Harsha–Kindler. -/
def bundleSelectorMap (selected : Y) : X → Y × X :=
  fun x => (selected, x)

/-- The bundled-selector map is injective. -/
theorem bundleSelectorMap_injective (selected : Y) :
    Function.Injective (bundleSelectorMap (X := X) selected) := by
  intro x y hxy
  exact congrArg Prod.snd hxy

/--
The bundled-selector map in polynomial-evaluation coordinates:
`x ↦ Sum.elim selected x`.
-/
def bundleSelectorEvalMap (selected : Y → K) : (X → K) → (Y ⊕ X → K) :=
  fun x => Sum.elim selected x

/-- The polynomial-evaluation bundled-selector map is injective. -/
theorem bundleSelectorEvalMap_injective (selected : Y → K) :
    Function.Injective (bundleSelectorEvalMap (K := K) (X := X) selected) := by
  intro x y hxy
  funext i
  exact congrFun hxy (Sum.inr i)

/--
The product-anchor map in polynomial-evaluation coordinates:
`x ↦ Sum.elim z₀ x`.
-/
def productAnchorEvalMap (z₀ : X → K) : (X → K) → (X ⊕ X → K) :=
  fun x => Sum.elim z₀ x

/-- The polynomial-evaluation product-anchor map is injective. -/
theorem productAnchorEvalMap_injective (z₀ : X → K) :
    Function.Injective (productAnchorEvalMap (K := K) z₀) := by
  intro x y hxy
  funext i
  exact congrFun hxy (Sum.inr i)

end

end LDE
end ReedMuller
end PCP.DHK
