import UniqueGames.ConstantRegime.Pinning.Near1.ExistsFromTriangularCover
import UniqueGames.ConstantRegime.Pinning.TailForcing.FamilyBaseCases

/-!
# ConstantRegime: reducing `near1Pinning_exists` to a local forcing core + triangular cover

The forcing-family construction separates tails by length:

* forcing data for tails of length `≥ 3` are supplied as an input;
* tails of length `1` and `2` use explicit pure-bias computations.

Accordingly, we define a `TailForcingCore d` supplying forcing data only for dimension lists with
`length ≥ 3`, and show how to extend it to a full `TailForcingFamily d`.

A triangular-cover statement for that family is an additional hypothesis in the reduction:

`TailForcingCore d` + `∃ τ₀ K, TriangularCoverParams ...` ⇒ `∃ τ K, Near1PinningParams d τ K`.
-/

namespace UniqueGames.ConstantRegime
open Boolean

noncomputable section

/-- A forcing core: forcing data only for tails of length `≥ 3`. -/
structure TailForcingCore (d : ℕ) where
  ε0 : ℝ
  hε0 : 0 < ε0
  hε0_lt_half : ε0 < (1 : ℝ) / 2
  Tcore : (dims : List ℕ) → Submodule F2 (Tensor dims)
  mem_of_high_bias_core :
    ∀ (dims : List ℕ) (s : Tensor dims),
      dims.length ≥ 3 → pureBias dims s ≥ 1 - ε0 → s ∈ Tcore dims

namespace TailForcingCore

open TailForcingFamily

variable {d : ℕ} (C : TailForcingCore d)

/-- Extend a forcing core to a full `TailForcingFamily d` using the axiom-free base cases for
tails of length `0/1/2`. -/
noncomputable def toTailForcingFamily : TailForcingFamily d :=
  TailForcingFamily.extendBaseCases (d := d)
    C.ε0 C.hε0 C.hε0_lt_half C.Tcore C.mem_of_high_bias_core

end TailForcingCore

section

open TailForcingCore TailForcingFamily

variable {d : ℕ} (C : TailForcingCore d)

theorem near1Pinning_exists_of_triangularCover_exists_core
    (hd3 : 3 ≤ d)
    (hCoverExists :
      ∃ (τ₀ : ℝ) (K : ℕ),
        TriangularCoverParams (F := TailForcingCore.toTailForcingFamily (C := C)) (τ := τ₀) K) :
    ∃ (τ : ℝ) (K : ℕ), Near1PinningParams d τ K := by
  -- This is exactly `Near1PinningExistsFromTriangularCover.near1Pinning_exists_of_triangularCover_exists`,
  -- applied to the extended family.
  simpa [TailForcingCore.toTailForcingFamily] using
    (ConstantRegime.near1Pinning_exists_of_triangularCover_exists
      (F := TailForcingCore.toTailForcingFamily (C := C))
      (d := d) hd3 hCoverExists)

end

end

end UniqueGames.ConstantRegime
