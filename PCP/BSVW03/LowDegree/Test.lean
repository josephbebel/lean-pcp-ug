import PCP.BSVW03.Basic
import Probability.Events.Basic
import PCP.Polynomial.AffineSubstitution
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# BSVW §4 — the derandomized low-degree test

This file fixes the vocabulary of §4 of

> Ben-Sasson, Sudan, Vadhan, Wigderson, *Randomness-efficient Low Degree Tests and Short PCPs
> via Epsilon-Biased Sets* (STOC'03),

and states the test itself.  The soundness analysis is in other files:

* Lemmas 4.2 and 4.3 (the sampling lemmas) — `PCP.BSVW03.LowDegree.LineSampling`;
* Lemma 4.4 (one round of correction) — `PCP.BSVW03.LowDegree.OneRoundCorrection`,
  `PCP.BSVW03.LowDegree.Correction`, `PCP.BSVW03.LowDegree.PlaneBivariate` and
  `PCP.BSVW03.LowDegree.Lemma44`;
* Theorem 4.1 — `PCP.BSVW03.LowDegree.Theorem41`.

## The test

BSVW §4 sets up lines: for `x, y ∈ 𝔽^m`,

> `ℓ_{x,y} := {x + t · y : t ∈ 𝔽}`.
> Let `𝕃` be the set of all possible lines in `𝔽^m`.  Each line `ℓ` is represented in roughly
> `|𝔽|²` ways above, so we fix some canonical parameterization of each line, i.e. a pair
> `(x, y)` such that `ℓ = ℓ_{x,y}`.

and then gives the test:

> **Derandomized Low Degree Test, `LDTest_S^{f,g}`:**
> 1. Select `x ∈ 𝔽^m`, `y ∈ S` uniformly and independently at random.
> 2. As in the RS Test, accept if `f` agrees with the line polynomial `g(ℓ_{x,y})` at `x`
>    (otherwise reject).

## Modelling the canonical parametrization

The paper's `𝕃` is a set of *geometric* lines together with a chosen parametrization of each, so
that `g(ℓ)(z)` is well defined for a point `z ∈ ℓ` (BSVW, footnote 4).  Instead of
a quotient, `LineSystem` below consists of the data the paper assumes: a type `Line` of lines,
the canonical line `through x y` in direction `direction y`, its parametrization `point`, and the
inverse `param` recovering a point's parameter, subject to the properties a canonical
parametrization has.

`PCP.BGHSV04.canonicalLineCarrier` (in `PCP.BGHSV04.Claim85.LineSection`) and
`PCP.BGHSV04.canonicalLinePoint` (in `PCP.BGHSV04.Verifier.RandomCarriers`) give a concrete
canonical parametrization of this kind; this file does not import them and states the structure
abstractly.
-/

namespace PCP.BSVW03
section


open scoped BigOperators
open Probability

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

/-- The paper's line `ℓ_{x,y} = {x + t · y : t ∈ 𝔽}`, as a parametrized map. -/
def linePoint {m : ℕ} (x y : Fin m → F) (t : F) : Fin m → F := x + t • y

omit [Fintype F] in
@[simp] theorem linePoint_zero {m : ℕ} (x y : Fin m → F) : linePoint x y 0 = x := by
  simp [linePoint]

/-- **A canonical parametrization of the pseudorandom lines** `𝕃 = {ℓ_{x,y} : x ∈ 𝔽^m, y ∈ S}`.

The fields say: `Line` is the type of lines used by the test; `through x y` is the canonical
representative of `ℓ_{x, direction y}`; `point ℓ` parametrizes `ℓ` affinely; `param ℓ` recovers a
point's parameter; and `through` really does enumerate `ℓ_{x, direction y}`. -/
structure LineSystem {m : ℕ} {Y : Type*} (direction : Y → (Fin m → F)) where
  /-- The type of canonically parametrized lines. -/
  Line : Type
  [fintypeLine : Fintype Line]
  /-- The canonical representative of the line through `x` in direction `direction y`. -/
  through : (Fin m → F) → Y → Line
  /-- The canonical parametrization of a line. -/
  point : Line → F → (Fin m → F)
  /-- The parameter of a point of a line, inverting `point`. -/
  param : Line → (Fin m → F) → F
  /-- `param` inverts `point`: the canonical parametrization is injective. -/
  param_point : ∀ ℓ (t : F), param ℓ (point ℓ t) = t
  /-- Lines are affine: `point ℓ t = b + t · v` for some base point `b` and direction `v`. -/
  point_affine : ∀ ℓ, ∃ b v : Fin m → F, ∀ t : F, point ℓ t = b + t • v
  /-- The canonical line through `x` in direction `direction y` traverses exactly
  `{x + t · direction y : t ∈ 𝔽}`. -/
  point_through : ∀ (x : Fin m → F) (y : Y) (t : F),
    ∃ s : F, point (through x y) s = linePoint x (direction y) t

attribute [instance] LineSystem.fintypeLine

variable {m : ℕ} {Y : Type*} [Fintype Y] {direction : Y → (Fin m → F)}

omit [Fintype F] [Fintype Y] in
/-- Every base point lies on its own canonical line. -/
theorem LineSystem.point_param_self (L : LineSystem direction) (x : Fin m → F) (y : Y) :
    L.point (L.through x y) (L.param (L.through x y) x) = x := by
  obtain ⟨s, hs⟩ := L.point_through x y 0
  rw [linePoint_zero] at hs
  calc L.point (L.through x y) (L.param (L.through x y) x)
      = L.point (L.through x y) (L.param (L.through x y) (L.point (L.through x y) s)) := by
        rw [hs]
    _ = L.point (L.through x y) s := by rw [L.param_point]
    _ = x := hs

/-- The readback `g(ℓ)(z)`: the value the line polynomial `g ℓ` assigns to a point `z` of `ℓ`,
via the canonical parametrization (BSVW, footnote 4). -/
def lineReadback (L : LineSystem direction) (g : L.Line → Polynomial F)
    (ℓ : L.Line) (z : Fin m → F) : F :=
  (g ℓ).eval (L.param ℓ z)

/-- **The derandomized low-degree test `LDTest_S^{f,g}`** (BSVW §4), as a rejection
probability: pick `x ∈ 𝔽^m` and `y ∈ S` uniformly and independently, and reject iff the line
polynomial supplied for `ℓ_{x, direction y}` disagrees with `f` at `x`. -/
def ldTestRejectionProb [DecidableEq F] (L : LineSystem direction)
    (f : (Fin m → F) → F) (g : L.Line → Polynomial F) : ℝ :=
  eventProb (fun s : (Fin m → F) × Y =>
    lineReadback L g (L.through s.1 s.2) s.1 ≠ f s.1)

theorem ldTestRejectionProb_nonneg [DecidableEq F] (L : LineSystem direction)
    (f : (Fin m → F) → F) (g : L.Line → Polynomial F) :
    0 ≤ ldTestRejectionProb L f g :=
  eventProb_nonneg _

/-! ### Completeness

If `f` is the evaluation of a polynomial of total degree at most `d`, then restricting that
polynomial to each canonical line gives a lines-oracle of degree at most `d` on which the test
never rejects.  This is the paper's remark that "If `f` is a degree `d` polynomial then one can
set `g(ℓ) = f|_ℓ`, so `f` agrees with all line polynomials on all points".

The degree bound on the restriction is `PCP.aeval_totalDegree_le`: substituting affine coordinate
functions does not raise total degree, and `point_affine` says the canonical parametrization is
affine. -/

/-- The restriction of `P` to the canonical line `ℓ`, as a univariate polynomial in the line
parameter. -/
def lineRestriction (L : LineSystem direction) (P : MvPolynomial (Fin m) F) (ℓ : L.Line) :
    MvPolynomial (Fin 1) F :=
  MvPolynomial.aeval
    (fun i : Fin m =>
      (MvPolynomial.C ((Classical.choose (L.point_affine ℓ)) i) +
        MvPolynomial.X 0 *
          MvPolynomial.C ((Classical.choose (Classical.choose_spec (L.point_affine ℓ))) i)))
    P

omit [Fintype F] [Fintype Y] in
/-- Convert the single-variable multivariate restriction to the univariate polynomial expected
by the line prover. -/
def lineRestrictionPolynomial (L : LineSystem direction) (P : MvPolynomial (Fin m) F)
    (ℓ : L.Line) : Polynomial F :=
  MvPolynomial.uniqueAlgEquiv F (Fin 1) (lineRestriction L P ℓ)

omit [Fintype F] [Fintype Y] in
/-- Under the one-variable equivalence, univariate degree is bounded by multivariate total
degree. -/
theorem uniqueAlgEquiv_natDegree_le_totalDegree (Q : MvPolynomial (Fin 1) F) :
    (MvPolynomial.uniqueAlgEquiv F (Fin 1) Q).natDegree ≤ Q.totalDegree := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [MvPolynomial.coeff_uniqueAlgEquiv]
  by_contra hne
  have hmem : Finsupp.single (0 : Fin 1) n ∈ Q.support :=
    MvPolynomial.mem_support_iff.mpr hne
  have hdeg := (MvPolynomial.degreeOf_le_iff.mp
    (MvPolynomial.degreeOf_le_totalDegree Q 0))
    (Finsupp.single (0 : Fin 1) n) hmem
  have : n ≤ Q.totalDegree := by simpa using hdeg
  omega

omit [Fintype F] [Fintype Y] in
/-- Restriction to an affine canonical line does not raise degree. -/
theorem lineRestrictionPolynomial_natDegree_le (L : LineSystem direction)
    (P : MvPolynomial (Fin m) F) (ℓ : L.Line) :
    (lineRestrictionPolynomial L P ℓ).natDegree ≤ P.totalDegree := by
  refine (uniqueAlgEquiv_natDegree_le_totalDegree (lineRestriction L P ℓ)).trans ?_
  unfold lineRestriction
  apply PCP.aeval_totalDegree_le
  intro i
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · simp
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    simp

omit [Fintype F] [Fintype Y] in
/-- Evaluating the univariate restriction at `t` is evaluation of the ambient polynomial at the
corresponding point of the canonical line. -/
theorem lineRestrictionPolynomial_eval (L : LineSystem direction)
    (P : MvPolynomial (Fin m) F) (ℓ : L.Line) (t : F) :
    (lineRestrictionPolynomial L P ℓ).eval t = MvPolynomial.eval (L.point ℓ t) P := by
  rw [lineRestrictionPolynomial]
  change
    ((MvPolynomial.uniqueAlgEquiv F (Fin 1) (lineRestriction L P ℓ)).eval₂
      (RingHom.id F) t) = _
  rw [MvPolynomial.eval₂_const_uniqueAlgEquiv]
  change MvPolynomial.eval (fun _ : Fin 1 => t) (lineRestriction L P ℓ) = _
  unfold lineRestriction
  rw [MvPolynomial.map_aeval]
  have hcomp :
      (MvPolynomial.eval (fun _ : Fin 1 => t)).comp
          (algebraMap F (MvPolynomial (Fin 1) F)) = RingHom.id F := by
    ext a
    simp
  rw [hcomp]
  simp only [MvPolynomial.eval_C, MvPolynomial.eval_X, map_add, map_mul]
  change MvPolynomial.eval
    (fun i =>
      (Classical.choose (L.point_affine ℓ)) i +
        t * (Classical.choose (Classical.choose_spec (L.point_affine ℓ))) i) P =
    MvPolynomial.eval (L.point ℓ t) P
  congr 2
  funext i
  let b : Fin m → F := Classical.choose (L.point_affine ℓ)
  let v : Fin m → F := Classical.choose (Classical.choose_spec (L.point_affine ℓ))
  have hpoint : ∀ s : F, L.point ℓ s = b + s • v :=
    Classical.choose_spec (Classical.choose_spec (L.point_affine ℓ))
  change b i + t * v i = L.point ℓ t i
  rw [hpoint]
  simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]

omit [Fintype F] [Fintype Y] in
/-- The honest canonical-line oracle of a degree-`d` polynomial. -/
def honestLinePolynomial (L : LineSystem direction) (P : MvPolynomial (Fin m) F)
    {d : ℕ} (hP : P.totalDegree ≤ d) (ℓ : L.Line) :
    {q : Polynomial F // q.natDegree ≤ d} :=
  ⟨lineRestrictionPolynomial L P ℓ,
    (lineRestrictionPolynomial_natDegree_le L P ℓ).trans hP⟩

omit [Fintype F] [Fintype Y] in
/-- The honest canonical-line answer reads back the ambient polynomial at the sampled point. -/
theorem honestLinePolynomial_readback (L : LineSystem direction)
    (P : MvPolynomial (Fin m) F) {d : ℕ} (hP : P.totalDegree ≤ d)
    (x : Fin m → F) (y : Y) :
    lineReadback L (fun ℓ => (honestLinePolynomial L P hP ℓ).1)
        (L.through x y) x = MvPolynomial.eval x P := by
  change (lineRestrictionPolynomial L P (L.through x y)).eval
      (L.param (L.through x y) x) = MvPolynomial.eval x P
  rw [lineRestrictionPolynomial_eval, L.point_param_self]

/-- The derandomized low-degree test has zero rejection probability against the honest line
restrictions of a degree-`d` polynomial. -/
theorem ldTestRejectionProb_honest_eq_zero [DecidableEq F]
    (L : LineSystem direction) (P : MvPolynomial (Fin m) F)
    {d : ℕ} (hP : P.totalDegree ≤ d) :
    ldTestRejectionProb L (fun x => MvPolynomial.eval x P)
      (fun ℓ => (honestLinePolynomial L P hP ℓ).1) = 0 := by
  unfold ldTestRejectionProb
  rw [show (fun sample : (Fin m → F) × Y =>
      lineReadback L (fun ℓ => (honestLinePolynomial L P hP ℓ).1)
          (L.through sample.1 sample.2) sample.1 ≠ MvPolynomial.eval sample.1 P) =
      fun _ => False by
    funext sample
    apply propext
    exact ⟨fun h => h (honestLinePolynomial_readback L P hP sample.1 sample.2),
      False.elim⟩]
  exact eventProb_false

/-! ### Farness

Farness from every polynomial of a given total degree, the negation of the closeness that
Theorem 4.1 concludes. -/

/-- `f : 𝔽^m → 𝔽` is `μ`-far from every polynomial of total degree at most `D`. -/
def farFromTotalDegree [DecidableEq F] (f : (Fin m → F) → F) (D : ℕ) (μ : ℝ) : Prop :=
  ∀ P : MvPolynomial (Fin m) F, P.totalDegree ≤ D →
    μ ≤ eventProb (fun x : Fin m → F => f x ≠ MvPolynomial.eval x P)

/-- The paper's `log |𝔽|` (all logarithms in BSVW03 are base `2`). -/
def fieldBitSize (F : Type*) [Fintype F] : ℝ := Real.logb 2 (Fintype.card F)

end

end
end PCP.BSVW03
