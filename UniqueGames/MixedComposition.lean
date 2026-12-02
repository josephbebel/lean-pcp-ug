import Slice.Agreement.MixedUG.ToOuter
import Slice.Agreement.MixedUG.Instance

/-!
# Mixed Unique Games composition

The end-to-end statements for the mixed tester `Slice.UniqueTester.mixUG`, which mixes an outer
unique game (weight `pEdge`) with two consistency tests (weights `pU`, `pV`):

* completeness: an outer labeling `ℓ : V → Label` induces a perfectly consistent oracle
  labeling of `Slice.UniqueTester.mixUG`, whose value is computed exactly;
* soundness: any oracle labeling of `Slice.UniqueTester.mixUG` of value at least `1 - eps`
  decodes to a coordinatewise labeling `g : V → Fin n → Label`, and some coordinate gives an
  outer labeling of value at least `1 - eps/pEdge - eps/pU - eps/pV`.

The proofs are in `Slice.Agreement.MixedUG.Instance`, `Slice.Agreement.MixedUG.Soundness` and
`Slice.Agreement.MixedUG.ToOuter`; this file restates them in the `UniqueGames` namespace.
-/

namespace UniqueGames

open scoped BigOperators
open BigOperators Finset

noncomputable section

section

variable {n r : ℕ}
variable {V : Type*}
variable {Label : Type*} [Fintype Label] [DecidableEq Label] [Nonempty Label]
variable {E : Type*} [Fintype E]

omit [Fintype Label] [Nonempty Label] in
/-- Completeness: the oracle induced by an outer labeling `ℓ` has value
`pEdge · val(ℓ) + pU + pV` in the mixed game. -/
theorem mixedUG_completeness
    {pEdge pU pV : NNReal}
    (hr : 0 < r) (hrn : r ≤ n)
    (hpSum : pEdge + pU + pV = 1)
    (ℓ : V → Label) (constr : E → Games.Unique.Constraint V Label) (w : E → NNReal)
    (hposW : (0 : ℝ) < (Slice.UniqueTester.totalWeight (E := E) w : ℝ)) :
    (Slice.UniqueTester.mixUG (n := n) (r := r) (V := V) (Label := Label) (E := E) pEdge pU pV constr w).val
        (Slice.UniqueTester.labelingOfOracle (n := n) (r := r) (V := V) (Label := Label)
          (Slice.UniqueTester.oracleOfLabeling (n := n) (r := r) ℓ))
      =
    (pEdge : ℝ) * (Slice.UniqueTester.outerUG (constr := constr) (w := w)).val ℓ
      + (pU : ℝ) + (pV : ℝ) := by
  simpa using
    Slice.UniqueTester.mixUG_val_oracleOfLabeling (n := n) (r := r) (V := V) (Label := Label) (E := E)
      (pEdge := pEdge) (pU := pU) (pV := pV) hr hrn hpSum ℓ constr w hposW

/-- Soundness: an oracle of mixed value at least `1 - eps` decodes, at some coordinate `i`, to an
outer labeling of value at least `1 - eps/pEdge - eps/pU - eps/pV`. -/
theorem mixedUG_decode_soundness
    {pEdge pU pV : NNReal} {eps : ℝ}
    (hr : 0 < r) (hrn : r ≤ n)
    (hpEdge : 0 < pEdge) (hpU : 0 < pU) (hpV : 0 < pV) (hpSum : pEdge + pU + pV = 1)
    (A : Slice.UniqueTester.Oracle n r V Label) (constr : E → Games.Unique.Constraint V Label) (w : E → NNReal)
    (hposW : (0 : ℝ) < (Slice.UniqueTester.totalWeight (E := E) w : ℝ))
    (hVal :
      (Slice.UniqueTester.mixUG (n := n) (r := r) (V := V) (Label := Label) (E := E) pEdge pU pV constr w).val
          (Slice.UniqueTester.labelingOfOracle (n := n) (r := r) (V := V) (Label := Label) A)
        ≥
      1 - eps) :
    ∃ i : Fin n,
      (Slice.UniqueTester.outerUG (constr := constr) (w := w)).val
          (Slice.UniqueTester.coordLabeling (n := n) (V := V) (Label := Label)
            (Slice.UniqueTester.pluralityDecodeOracle (n := n) (r := r) (V := V) (Label := Label) A) i)
        ≥
      1 - eps / (pEdge : ℝ) - eps / (pU : ℝ) - eps / (pV : ℝ) := by
  simpa using
    Slice.UniqueTester.exists_outerUG_val_ge_of_mixUG_val_ge (n := n) (r := r) (V := V) (Label := Label) (E := E)
      (pEdge := pEdge) (pU := pU) (pV := pV) (eps := eps)
      hr hrn hpEdge hpU hpV hpSum A constr w hposW hVal

/-- Completeness and soundness of the mixed tester together. -/
theorem mixedUG_composition
    {pEdge pU pV : NNReal}
    (hr : 0 < r) (hrn : r ≤ n)
    (hpEdge : 0 < pEdge) (hpU : 0 < pU) (hpV : 0 < pV) (hpSum : pEdge + pU + pV = 1)
    (constr : E → Games.Unique.Constraint V Label) (w : E → NNReal)
    (hposW : (0 : ℝ) < (Slice.UniqueTester.totalWeight (E := E) w : ℝ)) :
    (∀ ℓ : V → Label,
        (Slice.UniqueTester.mixUG (n := n) (r := r) (V := V) (Label := Label) (E := E) pEdge pU pV constr w).val
            (Slice.UniqueTester.labelingOfOracle (n := n) (r := r) (V := V) (Label := Label)
              (Slice.UniqueTester.oracleOfLabeling (n := n) (r := r) ℓ))
          =
        (pEdge : ℝ) * (Slice.UniqueTester.outerUG (constr := constr) (w := w)).val ℓ
          + (pU : ℝ) + (pV : ℝ))
      ∧
    (∀ (A : Slice.UniqueTester.Oracle n r V Label) (eps : ℝ),
        (Slice.UniqueTester.mixUG (n := n) (r := r) (V := V) (Label := Label) (E := E) pEdge pU pV constr w).val
            (Slice.UniqueTester.labelingOfOracle (n := n) (r := r) (V := V) (Label := Label) A)
          ≥
        1 - eps
          →
        ∃ i : Fin n,
          (Slice.UniqueTester.outerUG (constr := constr) (w := w)).val
              (Slice.UniqueTester.coordLabeling (n := n) (V := V) (Label := Label)
                (Slice.UniqueTester.pluralityDecodeOracle (n := n) (r := r) (V := V) (Label := Label) A) i)
            ≥
          1 - eps / (pEdge : ℝ) - eps / (pU : ℝ) - eps / (pV : ℝ)) := by
  refine ⟨?_, ?_⟩
  · intro ℓ
    exact
      mixedUG_completeness (n := n) (r := r) (V := V) (Label := Label) (E := E)
        (pEdge := pEdge) (pU := pU) (pV := pV) hr hrn hpSum ℓ constr w hposW
  · intro A eps hVal
    exact
      mixedUG_decode_soundness (n := n) (r := r) (V := V) (Label := Label) (E := E)
        (pEdge := pEdge) (pU := pU) (pV := pV) (eps := eps)
        hr hrn hpEdge hpU hpV hpSum A constr w hposW hVal

/-- Soundness with the three weights equal to `1/3`: the decoded outer labeling has value at least
`1 - 9·eps`. -/
theorem mixedUG_decode_soundness_oneThird
    {eps : ℝ}
    (hr : 0 < r) (hrn : r ≤ n)
    (A : Slice.UniqueTester.Oracle n r V Label) (constr : E → Games.Unique.Constraint V Label) (w : E → NNReal)
    (hposW : (0 : ℝ) < (Slice.UniqueTester.totalWeight (E := E) w : ℝ))
    (hVal :
      (Slice.UniqueTester.mixUG (n := n) (r := r) (V := V) (Label := Label) (E := E)
          (⟨(1 / 3 : ℝ), by positivity⟩ : NNReal)
          (⟨(1 / 3 : ℝ), by positivity⟩ : NNReal)
          (⟨(1 / 3 : ℝ), by positivity⟩ : NNReal)
          constr w).val
          (Slice.UniqueTester.labelingOfOracle (n := n) (r := r) (V := V) (Label := Label) A)
        ≥
      1 - eps) :
    ∃ i : Fin n,
      (Slice.UniqueTester.outerUG (constr := constr) (w := w)).val
          (Slice.UniqueTester.coordLabeling (n := n) (V := V) (Label := Label)
            (Slice.UniqueTester.pluralityDecodeOracle (n := n) (r := r) (V := V) (Label := Label) A) i)
        ≥
      1 - 9 * eps := by
  classical
  let p : NNReal := ⟨(1 / 3 : ℝ), by positivity⟩
  have hp : 0 < p := by
    change (0 : ℝ) < (p : ℝ)
    unfold p
    change (0 : ℝ) < (1 / 3 : ℝ)
    norm_num
  have hpSum : p + p + p = 1 := by
    apply Subtype.ext
    change (1 / 3 : ℝ) + (1 / 3 : ℝ) + (1 / 3 : ℝ) = (1 : ℝ)
    norm_num
  rcases
      mixedUG_decode_soundness (n := n) (r := r) (V := V) (Label := Label) (E := E)
        (pEdge := p) (pU := p) (pV := p) (eps := eps)
        hr hrn hp hp hp hpSum A constr w hposW (by simpa [p] using hVal) with
    ⟨i, hi⟩
  refine ⟨i, ?_⟩
  -- for `p = 1/3`, `1 - eps/p - eps/p - eps/p = 1 - 9 eps`
  have hdiv : eps / (p : ℝ) = 3 * eps := by
    change eps / (1 / 3 : ℝ) = 3 * eps
    field_simp
  have hrhs :
      1 - eps / (p : ℝ) - eps / (p : ℝ) - eps / (p : ℝ)
        =
      1 - 9 * eps := by
    simp [hdiv]
    ring
  simpa [hrhs] using hi

end

end

end UniqueGames
