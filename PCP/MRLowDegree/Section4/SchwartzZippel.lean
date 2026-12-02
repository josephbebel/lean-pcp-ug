import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import PCP.MRLowDegree.Section4.Flats
import PCP.Polynomial.AffineSubstitution
import Probability.Events.Basic

/-!
# Schwartz–Zippel on a subfield affine flat

The *relative representation* `affine_s(r)` of Moshkovitz–Raz (MR), *Sub-constant error low
degree test of almost-linear size*, §4, writes a represented affine flat
`a = affine(z; y₁..y_k)` as the coordinatewise affine map `r_s = z + Σ_i α_i y_i`: each ambient
coordinate `j` of a flat point is the affine function `base j + Σ_i αᵢ · (direction i j)` of the
relative parameters `α₁..α_k`.  The restriction `Q|_s(α) = Q(z + Σ α_i y_i)` is therefore the
polynomial substitution `aeval (flatParamPoly s) Q`, and §2 of the paper records that this
restriction is degree-preserving.

This file defines the affine substitution `flatParamPoly s : Fin m → MvPolynomial (Fin k) F`
and proves:

* `flatParamPoly_totalDegree_le`: each coordinate function has total degree `≤ 1`;
* `eval_flatParamPoly`, `eval_aeval_flatParamPoly`: evaluating the substitution at `w` gives
  the flat point `s.point w`, and `eval w (aeval σ P) = eval (s.point w) P`;
* `flatUniform_agreement_eventProb_le` and `flatUniform_agreement_eventProb_le_of_exists_ne`:
  two degree-`≤ d` polynomials that differ on the flat agree on at most a `d/|F|` fraction of
  its points (the Schwartz–Zippel step of Lemmas 7.1 and 8.2).
-/

namespace PCP.MRLowDegree
section

open MvPolynomial

open scoped BigOperators
open Probability

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/--
**Affine coordinate parameterization of a subfield flat.**  The `j`-th ambient
coordinate function of the represented flat `s`, as a polynomial in the `k`
relative parameters: `σ j = C(base j) + Σ_i C(algebraMap (direction i j)) · X i`.

This is the coordinatewise form of the §4 relative representation
`r_s = z + Σ_i α_i y_i`: evaluating `flatParamPoly s j` at the
parameter vector `w` returns `s.base j + Σ_i w_i · algebraMap (s.direction i j)`,
i.e. the `j`-th coordinate of `s.point w`.
-/
def flatParamPoly {k m : ℕ} (s : SubfieldAffineFlat K F k m) :
    Fin m → MvPolynomial (Fin k) F :=
  fun j => C (s.base j) +
    ∑ i : Fin k, C (algebraMap K F (s.direction i j)) * X i

/--
**The affine coordinate functions of a flat have total degree `≤ 1`.**  Each
`flatParamPoly s j` is the affine map `base j + Σ_i αᵢ · (direction i j)` in the
relative parameters, so the substitution is of degree `≤ 1`, as
`agreement_eventProb_le_of_ne_affine` requires.
-/
theorem flatParamPoly_totalDegree_le {k m : ℕ} (s : SubfieldAffineFlat K F k m)
    (j : Fin m) : (flatParamPoly s j).totalDegree ≤ 1 := by
  unfold flatParamPoly
  refine (totalDegree_add _ _).trans ?_
  apply max_le
  · rw [totalDegree_C]; omega
  · apply MvPolynomial.totalDegree_finsetSum_le
    intro i _hi
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, MvPolynomial.totalDegree_X]

/--
**Evaluation reproduces the flat point coordinate.**  Evaluating the affine
parameterization at a parameter point `w` returns the `j`-th coordinate of
the flat point `s.point w`:  `eval w (flatParamPoly s j) = (s.point w) j`.

So the map `w ↦ (j ↦ eval w (flatParamPoly s j))` is `s.point`, which by
`SubfieldAffineFlat.point_injective` is an injection onto the flat carrier.
-/
theorem eval_flatParamPoly {k m : ℕ} (s : SubfieldAffineFlat K F k m) (w : Fin k → F)
    (j : Fin m) : eval w (flatParamPoly s j) = s.point w j := by
  unfold flatParamPoly
  simp only [map_add, eval_C, map_sum, eval_mul, eval_X]
  show s.base j + ∑ i : Fin k, algebraMap K F (s.direction i j) * w i =
      (s.base + s.directionVector w) j
  simp only [Pi.add_apply]
  congr 1
  unfold SubfieldAffineFlat.directionVector subfieldCoordinateCombination
  apply Finset.sum_congr rfl
  intro i _
  ring

/--
**The restriction identity `Q|_s`.**  Evaluating the substituted polynomial
`aeval (flatParamPoly s) P` at a parameter point `w` equals evaluating `P` at the
flat point `s.point w`:  `eval w (aeval σ P) = eval (s.point w) P`.

This is the restriction `Q|_s(α) := Q(z + α₁ y₁ + ⋯ + α_k y_k)` of §2 (the
left-hand side is `Q|_s` evaluated at `α = w`, the right-hand side is `Q` at the
flat point).  Combined with `SubfieldAffineFlat.point_injective`, a uniform `w` pushes forward
to a uniform `x = s.point w` within the flat, which turns the Schwartz–Zippel bound
`agreement_eventProb_le_of_ne_affine` on the parameter cube into the bound
`Pr_{x ∈ s₁∩s₂}[X | ¬C] ≤ d/|F|` of Lemma 8.2.
-/
theorem eval_aeval_flatParamPoly {k m : ℕ} (s : SubfieldAffineFlat K F k m) (w : Fin k → F)
    (P : MvPolynomial (Fin m) F) :
    eval w (aeval (flatParamPoly s) P) = eval (s.point w) P := by
  have h1 : eval w (aeval (flatParamPoly s) P)
      = aeval w (aeval (flatParamPoly s) P) := by
    rw [aeval_eq_eval]
  rw [h1,
    show (aeval w (aeval (flatParamPoly s) P))
      = (aeval w).comp (aeval (flatParamPoly s)) P from rfl,
    comp_aeval]
  have hfun : (fun i => (aeval w) (flatParamPoly s i)) = s.point w := by
    funext i
    rw [aeval_eq_eval]
    exact eval_flatParamPoly s w i
  rw [hfun, aeval_eq_eval]

/--
**"Differ on the flat" gives distinct affine restrictions.**  If `P` and `Q`
disagree at some point `x` of the flat's carrier, their affine restrictions
`aeval (flatParamPoly s) P` and `aeval (flatParamPoly s) Q` are distinct
polynomials.

This is the polynomial form of the `¬C` hypothesis of Lemma 8.2
(`A(s₁) ≠ A(s₂)` on `a = s₁∩s₂`): a single witnessing flat point
`x = s.point w` (via `mem_carrier_iff`) forces the substituted polynomials to
differ at the parameter `w` (`eval_aeval_flatParamPoly`), hence to differ. -/
theorem flatParamPoly_aeval_ne_of_exists {k m : ℕ} (s : SubfieldAffineFlat K F k m)
    (P Q : MvPolynomial (Fin m) F)
    (hx : ∃ x ∈ s.carrier, eval x P ≠ eval x Q) :
    aeval (flatParamPoly s) P ≠ aeval (flatParamPoly s) Q := by
  obtain ⟨x, hxc, hne⟩ := hx
  obtain ⟨w, rfl⟩ := (s.mem_carrier_iff x).mp hxc
  intro heq
  apply hne
  rw [← eval_aeval_flatParamPoly s w P, ← eval_aeval_flatParamPoly s w Q, heq]

variable [Fintype F] [DecidableEq F]

/--
**Flat-uniform Schwartz–Zippel** (Lemma 7.1; Lemma 8.2).  For a represented subfield
affine flat `s` (e.g. the codimension-2 flat `a = s₁ ∩ s₂`) and degree-`≤ d` polynomials
`P, Q` whose affine restrictions to the flat differ
(`aeval (flatParamPoly s) Q ≠ aeval (flatParamPoly s) P`), the probability, over a uniformly
random point `x` in the flat's carrier, that `P` and `Q` agree at `x` is at most `d/|F|`:

  `Pr_{x ∈ a}[P(x) = Q(x)] ≤ d/|F|`.

This is the term `Pr[X | ¬C] ≤ d/|F|` of Lemma 8.2.  The proof applies the parameter-cube
bound `agreement_eventProb_le_of_ne_affine` (with `flatParamPoly_totalDegree_le`) and
transports it to the carrier with `Probability.eventProb_equiv` along the bijection
`SubfieldAffineFlat.coordinateEquivCarrier : Fᵏ ≃ {x // x ∈ s.carrier}`, matching the events
pointwise by `eval_aeval_flatParamPoly`.
-/
theorem flatUniform_agreement_eventProb_le {k m d : ℕ} (s : SubfieldAffineFlat K F k m)
    (P Q : MvPolynomial (Fin m) F) (hP : P.totalDegree ≤ d) (hQ : Q.totalDegree ≤ d)
    (hne : MvPolynomial.aeval (flatParamPoly s) Q ≠ MvPolynomial.aeval (flatParamPoly s) P) :
    eventProb (fun x : {x : Fin m → F // x ∈ s.carrier} =>
        MvPolynomial.eval (x : Fin m → F) Q = MvPolynomial.eval (x : Fin m → F) P) ≤
      (d : ℝ) / (Fintype.card F : ℝ) := by
  -- Degree-algebra Schwartz–Zippel on the parameter cube `Fᵏ`.
  have hbound := agreement_eventProb_le_of_ne_affine (flatParamPoly s)
    (flatParamPoly_totalDegree_le s) P Q hP hQ hne
  -- Transport the parameter-cube probability to the flat carrier along the coordinate
  -- bijection, matching events pointwise.
  have heq :
      eventProb (fun w : Fin k → F =>
          MvPolynomial.eval w (MvPolynomial.aeval (flatParamPoly s) Q) =
            MvPolynomial.eval w (MvPolynomial.aeval (flatParamPoly s) P)) =
        eventProb (fun x : {x : Fin m → F // x ∈ s.carrier} =>
          MvPolynomial.eval (x : Fin m → F) Q = MvPolynomial.eval (x : Fin m → F) P) := by
    refine eventProb_equiv s.coordinateEquivCarrier _ _ ?_
    intro w
    simp only [SubfieldAffineFlat.coordinateEquivCarrier_apply]
    rw [eval_aeval_flatParamPoly, eval_aeval_flatParamPoly]
  rw [← heq]
  exact hbound

/--
**Flat-uniform Schwartz–Zippel, paper `¬C` form** (Lemma 7.1, Lemma 8.2).  If
degree-`≤ d` polynomials `P, Q` *disagree somewhere on
the flat* `s` (the paper's `¬C`: `A(s₁) ≠ A(s₂)` on `a = s₁∩s₂`), then they agree
on at most a `d/|F|` fraction of the flat's points:

  `Pr_{x ∈ a}[Q(x) = P(x)] ≤ d/|F|`.

This restates `flatUniform_agreement_eventProb_le` with the directly usable
hypothesis "differ on the flat" (via `flatParamPoly_aeval_ne_of_exists`), which is
how Lemma 7.1 / Lemma 8.2 invoke Schwartz–Zippel after establishing that
the two oracle polynomials induce *different* restrictions on the intersection
flat. -/
theorem flatUniform_agreement_eventProb_le_of_exists_ne {k m d : ℕ}
    (s : SubfieldAffineFlat K F k m) (P Q : MvPolynomial (Fin m) F)
    (hP : P.totalDegree ≤ d) (hQ : Q.totalDegree ≤ d)
    (hdiff : ∃ x ∈ s.carrier, eval x P ≠ eval x Q) :
    eventProb (fun x : {x : Fin m → F // x ∈ s.carrier} =>
        MvPolynomial.eval (x : Fin m → F) Q = MvPolynomial.eval (x : Fin m → F) P) ≤
      (d : ℝ) / (Fintype.card F : ℝ) :=
  flatUniform_agreement_eventProb_le s P Q hP hQ
    (flatParamPoly_aeval_ne_of_exists s Q P (hdiff.imp (fun _ h => ⟨h.1, h.2.symm⟩)))

end

end
end PCP.MRLowDegree
