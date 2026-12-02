import Gaussian.RobustBorell.Epigraph.FlipHead
import Gaussian.RobustBorell.Epigraph.BoundaryNull

/-!
# Epigraph complements and the head flip

This file proves two facts used in the epigraph argument:

* the epigraph set `E(f) = {y | y 0 ≤ Φ⁻¹(f(tail y))}` and the hypograph set
  `H(f) = {y | Φ⁻¹(f(tail y)) ≤ y 0}` are complements of each other up to the graph
  `{y | y 0 = Φ⁻¹(f(tail y))}`, which has Gaussian measure `0`;
* the head flip `flipHead` pulls `E(1-f)` back to `H(f)` when `0 < f < 1` (so that
  `Φ⁻¹(1-p) = -Φ⁻¹(p)` applies), hence to the complement of `E(f)` up to a null set.

So complements, and `<` versus `≤`, can be exchanged without changing Gaussian measures.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

namespace OneFunc

/-! ## Relating `hypographSet` to the generic `hypographSet'` -/

lemma hypographSet_eq_hypographSet'_quantile (f : (Fin n → ℝ) → ℝ) :
    hypographSet (n := n) f =
      hypographSet' (n := n) (fun x => stdNormalQuantile (f x)) := by
  rfl

/-! ## Hypograph vs complement of epigraph (null boundary) -/

/-- For measurable `f`, the hypograph set `H(f)` and the complement of the epigraph set `E(f)`
differ by a set of standard Gaussian measure `0`. -/
theorem gaussianMeasure'_symmDiff_hypographSet_compl_epigraphSet_eq_zero
    (f : (Fin n → ℝ) → ℝ) (hf : Measurable f) :
    gaussianMeasure' (n + 1)
        (symmDiff (hypographSet (n := n) f) (Set.compl (epigraphSet (n := n) f))) = 0 := by
  -- Apply the generic boundary-null lemma with `h := Φ⁻¹ ∘ f`.
  have hh : Measurable fun x => stdNormalQuantile (f x) :=
    measurable_stdNormalQuantile.comp hf
  -- `hypographSet` is definitionally `hypographSet'` with `h := Φ⁻¹ ∘ f`, and
  -- `{y | y 0 ≤ h(tail y)}` is `epigraphSet`.
  simpa [hypographSet_eq_hypographSet'_quantile (n := n) (f := f), epigraphSet] using
    (gaussianMeasure'_symmDiff_hypographSet'_compl_epigraphSet_eq_zero (n := n)
      (h := fun x => stdNormalQuantile (f x)) hh)

/-! ## `flipHead` identifies `E(1-f)` with the complement of `E(f)` up to null sets -/

/-- For measurable `f` with `0 < f < 1`, the preimage of `E(1-f)` under `flipHead` and the
complement of `E(f)` differ by a set of standard Gaussian measure `0`. -/
theorem gaussianMeasure'_symmDiff_preimage_flipHead_epigraphSet_one_sub_compl_epigraphSet_eq_zero
    (f : (Fin n → ℝ) → ℝ)
    (hf : Measurable f)
    (hf_strict : ∀ x, 0 < f x ∧ f x < 1) :
    gaussianMeasure' (n + 1)
        (symmDiff ((flipHead (n := n)) ⁻¹' (epigraphSet (n := n) (fun x => 1 - f x)))
          (Set.compl (epigraphSet (n := n) f))) = 0 := by
  -- `flipHead` turns `E(1-f)` into the hypograph set of `f`.
  have hflip :
      (flipHead (n := n)) ⁻¹' (epigraphSet (n := n) (fun x => 1 - f x)) =
        hypographSet (n := n) f :=
    flipHead_preimage_epigraphSet_one_sub_eq_hypographSet (n := n) (f := f) hf_strict
  -- The hypograph differs from `compl (E(f))` only on a null boundary.
  have hnull :
      gaussianMeasure' (n + 1)
          (symmDiff (hypographSet (n := n) f) (Set.compl (epigraphSet (n := n) f))) = 0 :=
    gaussianMeasure'_symmDiff_hypographSet_compl_epigraphSet_eq_zero (n := n) (f := f) hf
  simpa [hflip] using hnull

end OneFunc

end

end Gaussian.RobustBorell
