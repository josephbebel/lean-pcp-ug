import PCP.BGHSV04.Bundle.Physical.Verifier
import PCP.BGHSV04.Binary.ECC

/-!
# Query complexity of the bundled algebraic verifier, at any ambient dimension

Theorem 3.1's conclusion is

> decision complexity `n^{1/m} · poly(log n, 1/δ)`, which also upper-bounds the query complexity

and this is where the parameter `m` matters: the point of the §6.2 arithmetization over
`H^m ⊆ F^m` with `|H| = n^{1/m}` and `|F| = c_F m²|H|` is that a line in `F^m` has
`|F| = n^{1/m}·poly` points, whereas at `m = 1` it has `Θ(n)` points.

`PCP.BGHSV04.exists_mainConstruct` (`PCP.BGHSV04.MainConstruct.Assembly`) quantifies `queryCount`
existentially with no bound, so it does not state this.  This file proves the first ingredient of
that bound.  It is independent of the dimension because of the §8.2 bundling: after bundling, the
set of physical query positions (`bundledPhysicalAlgebraicQuerySlot`,
`PCP.BGHSV04.Bundle.Physical.Verifier`) contains no proof-component index, so its size depends on
neither the number of layers `l` nor the ambient dimension `m`.  It is `5|F| + h`: five lines'
worth of points plus the interpolation nodes (`bundledPhysicalAlgebraicQueryCount_eq`).

**Which query set this is.**  `bundledPhysicalAlgebraicQuerySlot` is the query set of the `m = 1`
verifier.  At `m ≥ 2` the Zero-Propagation test needs a second line (the current stage is read on
`S^{-1}(L)`, as the Edge-Consistency test already reads `L` and `S^{-1}(L)`), so the general-`m`
query set is `bundledPhysicalGeneralQuerySlot` (`PCP.BGHSV04.General.Zero.QueryCarrier`), of size
`6|F| + h` (`bundledPhysicalGeneralQueryCount_eq`); its `m`-th power bound, with constant
`7·2^c`, is `bundledPhysicalGeneralQueryCount_pow_lt_of_blockHeight`, the general-`m` analogue of
`bundledPhysicalAlgebraicQueryCount_pow_lt_of_blockHeight` (`PCP.BGHSV04.Fanout.BlockPadding`).
The count below is the `m = 1` verifier's, not the general-`m` one.  (The general-`m` count is not
stated here because `PCP.BGHSV04.General.Zero.QueryCarrier` imports
`PCP.BGHSV04.Fanout.BlockPadding`, which imports this file.)

This independence is what §8.2 is for (without bundling, in the paper's words, "the number of bits
read by a single Low-Degree Test is about `1/lm` times the query complexity"), and it reduces the
general-`m` query-complexity bound to bounding `|F|` and `h`, i.e. to routing the node name through
`H^m` instead of a single field coordinate, which makes `|F| = Θ(n^{1/m})` rather than `Θ(n)`
(`PCP.BGHSV04.General.Parameters.Field`).
-/

namespace PCP.BGHSV04
section

noncomputable section

/-- **The bundled physical query count is `5|F| + h`.**

The five `|F|` summands are: the Low-Degree line, the two Edge-Consistency lines `L` and `S^{-1}(L)`
of the paper's §8.2, the Zero-Propagation line, and the Identity fiber; the `h` is the
interpolation-node block of the Zero-Propagation test.

The count involves neither the layer count `l`, nor the number of constraint stages `m + 1`, nor
the ambient dimension.  Without bundling, each test's read set would be a `Θ(1/lm)` fraction of the
local view; Equation (5) removes both factors. -/
theorem bundledPhysicalAlgebraicQueryCount_eq
    (F : Type*) [Fintype F] (h : ℕ) :
    bundledPhysicalAlgebraicQueryCount F h = 5 * Fintype.card F + h := by
  simp only [bundledPhysicalAlgebraicQueryCount, bundledPhysicalAlgebraicQuerySlot,
    Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- The bundled physical query count is positive as soon as the field is, which is the `hQ`
side condition used in `PCP.BGHSV04.Bundle.Physical.ValidDistance`,
`PCP.BGHSV04.Bundle.Physical.MalformedAverage` and `PCP.BGHSV04.Bundle.Physical.MalformedDistance`.
-/
theorem bundledPhysicalAlgebraicQueryCount_pos
    (F : Type*) [Fintype F] [Nonempty F] (h : ℕ) :
    0 < bundledPhysicalAlgebraicQueryCount F h := by
  rw [bundledPhysicalAlgebraicQueryCount_eq]
  have hF : 0 < Fintype.card F := Fintype.card_pos
  omega

/-- After the block ECC is attached, the binary query count is
`(5|F| + h) · (bundleBits + eccBlockLength bundleBits)`.

This is the quantity Theorem 3.1 must bound by `n^{1/m}·poly(log n, 1/δ)`: `bundleBits` is
logarithmic in the proof alphabet, and `eccBlockLength` is linear in `bundleBits`, so the whole
expression is `(5|F| + h) · poly(log n)`. -/
theorem binaryQueryCount_bundledPhysicalAlgebraic_eq
    (F : Type*) [Fintype F] (h bundleBits : ℕ) :
    binaryQueryCount bundleBits (bundledPhysicalAlgebraicQueryCount F h) =
      (5 * Fintype.card F + h) * (bundleBits + eccBlockLength bundleBits) := by
  rw [binaryQueryCount, bundledPhysicalAlgebraicQueryCount_eq]

/-- The bundled proof has one position per ambient point, so its length is `|F|^m` — the paper's
`|F^m|`, which is `Θ(n)` for the intended parameter choice `|H|^m = n`, `|F| = c_F m²|H|` (proof
length `poly(m^m, log n)·n`).  Unlike the query count this *does* depend on the
ambient dimension, and it is bounded, not reduced, by increasing `m`. -/
theorem bundledProofLength_eq_pow
    (F : Type*) [Fintype F] (m : ℕ) :
    bundledProofLength F m = Fintype.card F ^ m :=
  bundledProofLength_eq m

end

end
end PCP.BGHSV04
