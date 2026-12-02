import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Boolean degree-1 functions: core definitions

Source: Filmus and Ihringer, *Boolean degree 1 functions on some classical
association schemes*, arXiv:1801.06034v4, §2.1 and §2.3.

The generic coordinate system consists of a domain `D`, a finite index type `ι`,
and functions `coord : ι → D → ℝ`. `IsBooleanDegreeOne coord f` says that `f`
is Boolean-valued and has a representation `f = c + ∑ i, cᵢ * coord i`.
The generic definition does not require the coordinates themselves to be
Boolean-valued; concrete instances provide coordinate indicators.

`IsCoordinateInduced` and `isBooleanDegreeOne_restrict` formalize the
coordinate-induced subgraph notion and its restriction lemma (Lemma 2.3).
The Johnson, Grassmann, multislice, polar, and symmetric-group instances in the other modules of
`Grassmann.DegreeOne` specialize these definitions.
-/

namespace Grassmann.DegreeOne

noncomputable section

open scoped BigOperators

variable {D ι : Type*}

/-- `f` is `{0,1}`-valued. -/
def IsBoolean (f : D → ℝ) : Prop := ∀ x, f x = 0 ∨ f x = 1

/-- **Boolean degree-1 function** (paper §2.1).

Given a finite family of *coordinate indicator functions* `coord : ι → D → ℝ`, a function
`f : D → ℝ` is a Boolean degree-1 function relative to `coord` if `f` is `{0,1}`-valued and
`f = c + ∑ i, cᵢ * coord i` for some real constants `c` and `(cᵢ)`.

Note that `coord i` itself is *not* required to be `{0,1}`-valued by this definition; in every
concrete instance below it in fact is (that is how the paper sets things up), but the algebraic
content of "degree 1" does not need it. -/
def IsBooleanDegreeOne [Fintype ι] (coord : ι → D → ℝ) (f : D → ℝ) : Prop :=
  IsBoolean f ∧ ∃ (c : ℝ) (coeff : ι → ℝ), ∀ x, f x = c + ∑ i, coeff i * coord i x

section Basic

variable [Fintype ι] {coord : ι → D → ℝ}

/-- A Boolean degree-1 function is in particular Boolean. -/
theorem isBoolean_of_isBooleanDegreeOne {f : D → ℝ} (hf : IsBooleanDegreeOne coord f) :
    IsBoolean f :=
  hf.1

/-- **Complementation preserves Boolean degree 1.**

If `f = c + ∑ cᵢ * coord i`, then `1 - f = (1 - c) + ∑ (-cᵢ) * coord i`, and `1 - f` is Boolean
whenever `f` is. This is the algebraic content behind the paper's `f^- := 1 - f` notation. -/
theorem isBooleanDegreeOne_compl {f : D → ℝ} (hf : IsBooleanDegreeOne coord f) :
    IsBooleanDegreeOne coord (fun x => 1 - f x) := by
  obtain ⟨hbool, c, coeff, heq⟩ := hf
  refine ⟨fun x => ?_, 1 - c, fun i => -coeff i, fun x => ?_⟩
  · rcases hbool x with h | h <;> simp [h]
  · show 1 - f x = 1 - c + ∑ i, -coeff i * coord i x
    rw [heq x]
    simp only [neg_mul, Finset.sum_neg_distrib]
    ring

/-- **Constant functions are Boolean degree 1.**

Taking every coefficient to be `0` realizes any Boolean constant `c ∈ {0,1}` as a Boolean
degree-1 function. -/
theorem isBooleanDegreeOne_const {c : ℝ} (hc : c = 0 ∨ c = 1) :
    IsBooleanDegreeOne coord (fun _ => c) := by
  refine ⟨fun _ => hc, c, fun _ => 0, fun _ => ?_⟩
  simp

/-- **A `{0,1}`-valued coordinate is itself Boolean degree 1.**

Realized with constant term `0` and all coefficients `0` except the coefficient `1` at `j`. -/
theorem isBooleanDegreeOne_coordIndicator [DecidableEq ι] {j : ι} (hj : IsBoolean (coord j)) :
    IsBooleanDegreeOne coord (coord j) := by
  refine ⟨hj, 0, fun i => if i = j then 1 else 0, fun x => ?_⟩
  have h0 : ∀ i ∈ (Finset.univ : Finset ι), i ≠ j →
      (if i = j then (1 : ℝ) else 0) * coord i x = 0 := by
    intro i _ hij; simp [hij]
  have h1 : j ∉ (Finset.univ : Finset ι) →
      (if j = j then (1 : ℝ) else 0) * coord j x = 0 :=
    fun h => absurd (Finset.mem_univ j) h
  rw [Finset.sum_eq_single j h0 h1]
  simp

end Basic

/-- **Coordinate-induced subgraph** (paper §2.3).

`Γ'` (domain `D'`, coordinates `coord'`) is a coordinate-induced subgraph of `Γ` (domain `D`,
coordinates `coord`) via the vertex embedding `emb : D' → D` if the indicator functions of
`Γ'`'s coordinates are *exactly* the restrictions along `emb` of `Γ`'s indicator functions, for
the same index set `ι`.

This is a real (checkable, sometimes false) condition even when `D'` is presented as a
subtype of `D`: `Γ'` may come with its *own* natural coordinate system that happens to differ
from the restriction of `Γ`'s (the paper's example: `J(3,2)` embeds as an induced subgraph of
the Fano-plane Grassmann graph `J_2(3,2)`, but is not coordinate-induced, since `J(3,2)`'s
natural coordinates are indexed by `[3]` while the ambient graph's are indexed by points of the
Fano plane). -/
structure IsCoordinateInduced {D' : Type*} (coord : ι → D → ℝ) (coord' : ι → D' → ℝ)
    (emb : D' → D) : Prop where
  /-- `emb` realizes `Γ'` as an induced subgraph: distinct vertices of `Γ'` are distinct
  vertices of `Γ`. -/
  emb_injective : Function.Injective emb
  /-- `Γ'`'s coordinate indicators are `Γ`'s, restricted along `emb`. -/
  restrict_eq : ∀ i x, coord' i x = coord i (emb x)

/-- **Lemma 2.3 of Filmus–Ihringer.**

If `f` is a Boolean degree-1 function on `Γ` and `Γ'` is a coordinate-induced subgraph of `Γ`,
then the restriction of `f` to `Γ'` is again Boolean degree 1 (with the *same* constant and
coefficients). -/
theorem isBooleanDegreeOne_restrict [Fintype ι] {D' : Type*} {coord : ι → D → ℝ}
    {coord' : ι → D' → ℝ} {emb : D' → D} (h : IsCoordinateInduced coord coord' emb) {f : D → ℝ}
    (hf : IsBooleanDegreeOne coord f) : IsBooleanDegreeOne coord' (f ∘ emb) := by
  obtain ⟨hbool, c, coeff, heq⟩ := hf
  refine ⟨fun x => hbool (emb x), c, coeff, fun x => ?_⟩
  show f (emb x) = c + ∑ i, coeff i * coord' i x
  rw [heq (emb x)]
  refine congrArg (c + ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [h.restrict_eq i x]

end

end Grassmann.DegreeOne
