import PCP.ALMSS.Defs

/-!
# Canonical line charts

To make the best line oracle (and hence ALMSS Lemma 66's shear) tie-independent,
the oracle must be indexed by the *geometric line*, not by an `(x,h)`
parameterization: two parameterizations of the same line can choose different
tie-broken best polynomials.

This module provides a canonical basepoint per parameterized line: for a direction
`h` with a nonzero pivot coordinate, `canonBase x h` is the point on the line
`{x + t·h}` whose pivot coordinate is `0`.  It is *line-invariant* — independent of
the basepoint `x` along the line — and the parameter shift relating `x` to
`canonBase x h` is `shiftCoord x h`.

Key facts:
* `lineRestr_canonBase`: `f` at `x + t·h` equals the canonical restriction at
  parameter `shiftCoord x h + t` (unconditional);
* `shiftCoord_lineMap` / `canonBase_lineMap`: line-invariance (for `h ≠ 0`).
-/

namespace PCP.ALMSS
section



noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}

/-- The parameter shift taking the basepoint `x` to the canonical basepoint of the
line `{x + t·h}` (the point with zero pivot coordinate).  `0` when `h = 0`. -/
noncomputable def shiftCoord (x h : Fin m → F) : F := by
  classical
  exact if hh : ∃ i, h i ≠ 0 then x hh.choose / h hh.choose else 0

/-- The canonical basepoint of the line `{x + t·h}`: `x` shifted back by
`shiftCoord x h · h`.  Line-invariant for `h ≠ 0`. -/
def canonBase (x h : Fin m → F) : Fin m → F := fun i => x i - shiftCoord x h * h i

omit [Fintype F] in
/-- The point `x + t·h` is the canonical restriction evaluated at parameter
`shiftCoord x h + t`. -/
theorem lineRestr_canonBase (f : (Fin m → F) → F) (x h : Fin m → F) (t : F) :
    lineRestr f (canonBase x h) h (shiftCoord x h + t) = f (lineMap x h t) := by
  unfold lineRestr lineMap canonBase
  congr 1
  funext i
  ring

omit [Fintype F] in
/-- Line-invariance of the parameter shift: moving the basepoint along the line by
`t₀` shifts the canonical parameter by `t₀`. -/
theorem shiftCoord_lineMap (x h : Fin m → F) (t₀ : F) (hh : ∃ i, h i ≠ 0) :
    shiftCoord (lineMap x h t₀) h = shiftCoord x h + t₀ := by
  unfold shiftCoord
  rw [dite_eq_left hh, dite_eq_left hh]
  have hpiv : h hh.choose ≠ 0 := hh.choose_spec
  unfold lineMap
  field_simp

omit [Fintype F] in
/-- Line-invariance of the canonical basepoint: it is independent of the chosen
basepoint along the line (for `h ≠ 0`). -/
theorem canonBase_lineMap (x h : Fin m → F) (t₀ : F) (hh : ∃ i, h i ≠ 0) :
    canonBase (lineMap x h t₀) h = canonBase x h := by
  unfold canonBase
  funext i
  rw [shiftCoord_lineMap x h t₀ hh]
  unfold lineMap
  ring

end

end
end PCP.ALMSS
