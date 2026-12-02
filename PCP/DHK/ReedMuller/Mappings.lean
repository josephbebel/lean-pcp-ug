import Codes.ReedMuller.ConstructionAlgebra

/-!
# The mapping claim of the Reed–Muller decoder

This file formalizes the finite algebra behind Claim 6.13 of Dinur–Harsha–Kindler
(arXiv:1505.06362).  The paper builds a chain of injective maps

`F^{m₁} → F^{m₂} → F^{m₃} → F^{m₄}`

along which each Reed–Muller proof function `g₂, g₃, g₄` restricts to the previous one.  The
only nontrivial step is bundling: a family of low-degree functions is combined into a single
function `g₄`, and an index-selector point recovers the desired member of the family.
`dhk_claim_mappings_generic` states the claim for arbitrary functions.
-/

namespace PCP.DHK
namespace ReedMuller
open Codes.ReedMuller

open scoped BigOperators

noncomputable section

variable {K X X₁ X₂ Y I : Type*}

/--
Selector data for the bundling step in Claim 6.13 of Dinur–Harsha–Kindler: weights
`weight y i` and, for every index `i`, a point `selected i` at which the weight of `i` is `1` and
every other weight is `0`.
-/
structure BundlingSelector (Y I K : Type*) [Zero K] [One K] where
  weight : Y → I → K
  selected : I → Y
  weight_selected_self : ∀ i, weight (selected i) i = 1
  weight_selected_other : ∀ i j, j ≠ i → weight (selected i) j = 0

/--
The bundled function `g₄(y,x) = ∑ᵢ qᵢ(x) w(y,i)` of Claim 6.13 of Dinur–Harsha–Kindler.
-/
def bundledFamily [Fintype I] [Semiring K]
    (q : I → X → K) (w : Y → I → K) : Y × X → K :=
  fun yx => ∑ i : I, q i yx.2 * w yx.1 i

/--
At a selector point the bundled function recovers the selected member:
`g₄(selected i, x) = qᵢ(x)`.
-/
theorem bundledFamily_selected [Fintype I] [DecidableEq I] [Semiring K]
    (q : I → X → K) (S : BundlingSelector Y I K) (i : I) (x : X) :
    bundledFamily q S.weight (S.selected i, x) = q i x := by
  unfold bundledFamily
  rw [Finset.sum_eq_single i]
  · rw [S.weight_selected_self]
    simp
  · intro j _hj hji
    rw [S.weight_selected_other i j hji]
    simp
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- The paper's second injection, `x ↦ (z₀,x)`. -/
def sigmaProductAnchor (z0 : X) : X → X × X :=
  fun x => (z0, x)

/-- The paper's second injection is injective. -/
theorem sigmaProductAnchor_injective (z0 : X) :
    Function.Injective (sigmaProductAnchor z0 : X → X × X) := by
  intro x y hxy
  exact congrArg Prod.snd hxy

/-- The paper's third injection, `x ↦ (selected i,x)`, into the bundled layer. -/
def sigmaBundleSelector [Zero K] [One K] (S : BundlingSelector Y I K) (i : I) :
    X → Y × X :=
  fun x => (S.selected i, x)

/-- The paper's third injection is injective. -/
theorem sigmaBundleSelector_injective [Zero K] [One K]
    (S : BundlingSelector Y I K) (i : I) :
    Function.Injective (sigmaBundleSelector (X := X) S i) := by
  intro x y hxy
  exact congrArg Prod.snd hxy

/--
Claim 6.13 of Dinur–Harsha–Kindler for arbitrary functions.

Assume `g₂` restricts to `g₁` along an injective map `sigma₁`, `g₂(z₀) = 1`, and the bundled
family `q` has the product lift `g₃(x,y) = g₂(x) g₂(y)` at index `idxG₃`.  Then there are three
injective maps along which `g₂`, `g₃` and `g₄` restrict to `g₁`, `g₂` and `g₃` respectively.
-/
theorem dhk_claim_mappings_generic [Fintype I] [DecidableEq I] [Semiring K]
    (g₁ : X₁ → K) (g₂ : X₂ → K)
    (sigma₁ : X₁ → X₂) (hsigma₁ : Function.Injective sigma₁)
    (h12 : ∀ x, g₂ (sigma₁ x) = g₁ x)
    (z0 : X₂) (hz0 : g₂ z0 = 1)
    (q : I → X₂ × X₂ → K) (S : BundlingSelector Y I K) (idxG₃ : I)
    (hq : ∀ x, q idxG₃ x = productLift g₂ x) :
    ∃ sigma₁' : X₁ → X₂,
    ∃ sigma₂ : X₂ → X₂ × X₂,
    ∃ sigma₃ : X₂ × X₂ → Y × (X₂ × X₂),
      Function.Injective sigma₁' ∧
      Function.Injective sigma₂ ∧
      Function.Injective sigma₃ ∧
      (∀ x, g₂ (sigma₁' x) = g₁ x) ∧
      (∀ x, productLift g₂ (sigma₂ x) = g₂ x) ∧
      (∀ x, bundledFamily q S.weight (sigma₃ x) = productLift g₂ x) := by
  refine ⟨sigma₁, sigmaProductAnchor z0, sigmaBundleSelector S idxG₃,
    hsigma₁, sigmaProductAnchor_injective z0,
    sigmaBundleSelector_injective (X := X₂ × X₂) S idxG₃, h12, ?_, ?_⟩
  · intro x
    exact productLift_anchor_left g₂ hz0 x
  · intro x
    rw [sigmaBundleSelector, bundledFamily_selected]
    exact hq x

end

end ReedMuller
end PCP.DHK
