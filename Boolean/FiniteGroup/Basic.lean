import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Probability.Average.Basic

/-!
# Finite `F₂`-vector spaces: ambient definitions

The finite `F₂`-vector-space / additive-group setting for Fourier analysis over `F₂`:

- a base field `F2 := ZMod 2`,
- a convenient concrete model `Vec n := Fin n → F2`,
- Walsh characters `χ` valued in `{±1} ⊆ ℝ` from an `F₂`-bilinear pairing,
- uniform expectation `avg` and the induced real inner product `ip` / `l2sq`.
-/

namespace Boolean

open scoped BigOperators

/-- The field `F₂`. -/
abbrev F2 := ZMod 2

/-- The coordinate model `Fin n → F₂` of the `F₂`-vector space `F₂ⁿ`. -/
abbrev Vec (n : ℕ) : Type := Fin n → F2

noncomputable section

section Finite

variable {G : Type*} [Fintype G]

/-- Uniform expectation on a finite type. -/
noncomputable abbrev avg (f : G → ℝ) : ℝ := Probability.avg f

/-- Real inner product induced by `avg`: `⟪f,g⟫ = 𝔼[f*g]`. -/
noncomputable def ip (f g : G → ℝ) : ℝ :=
  avg (fun x => f x * g x)

/-- Squared `L²` norm: `‖f‖₂²`. -/
noncomputable abbrev l2sq (f : G → ℝ) : ℝ := ip f f

end Finite

section Pairing

universe u

variable {G : Type u} [AddCommGroup G] [Module F2 G]

/-- An `F₂`-bilinear pairing on `G`. -/
abbrev Pairing (G : Type u) [AddCommGroup G] [Module F2 G] :=
  LinearMap.BilinForm F2 G

/-- The `{±1}`-valued character associated to an `F₂`-bilinear pairing. -/
noncomputable def chi (B : Pairing G) (r : G) : G → ℝ :=
  fun x => if B r x = 0 then (1 : ℝ) else (-1 : ℝ)

end Pairing

end

end Boolean
