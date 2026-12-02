import PCP.BGHSV04.LowDegree.Rejection
import PCP.BGHSV04.Verifier.LinePolynomial
import PCP.BGHSV04.Claim85.Sampling
import PCP.BSVW03.LowDegree.Theorem41
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Theorem B.4: the randomness-efficient low-degree test of Ben-Sasson, Sudan, Vadhan and Wigderson

Appendix B of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan [BGHSV04], *Robust PCPs of
Proximity*, quotes, as its Theorem B.4, Theorem 4.1 of Ben-Sasson, Sudan, Vadhan and Wigderson
[BSVW03]:

> **Theorem B.4** ([BSVW03], Theorem 4.1)  There exists a universal constant `α > 0` such that
> the following holds.  Let `d ≤ |F|/3`, `m ≤ α|F|/log|F|`, `S ⊆ F^m` be a `λ`-biased set for
> `λ ≤ α/(m log|F|)`, and `δ ≤ α`.  Then, for every `f : F^m → F` and `g : 𝕃 → P_d` such that
> `f` is at least `4δ`-far from any polynomial of degree at most `md`, we have
> `Pr[LDT_{S,d}^{f,g} = rej] > δ`.

Here `𝕃 = {l_{x,y} : x ∈ F^m, y ∈ S}` is the set of pseudorandom lines, each parametrized
canonically, and `LDT_{S,d}^{f,g}` picks `l ← 𝕃` and `t ← F` uniformly and independently and
rejects iff `g(l)(t) ≠ f(l(t))`.

This is a result of [BSVW03], which [BGHSV04] cites (in §6.4 and §8.1).  It is proved in the
`PCP.BSVW03` component as `PCP.BSVW03.exists_lowDegreeAnalysis'` /
`PCP.BSVW03.exists_lowDegreeAnalysis_alpha`, and
`exists_bsvwLowDegreeTestConstant` below is derived from it in two steps:

1. `canonicalLineSystem` instantiates `PCP.BSVW03.LineSystem` with this component's canonical
   lines (`canonicalLineCarrier`), `isCanonicalLineSystem_canonicalLineSystem` verifies BSVW's
   canonicity condition, and
   `canonicalLineTestRejectionProb_eq_ldTestRejectionProb` identifies the two rejection
   probabilities (via the chart `canonicalLineChartEquiv`, which trades a uniform
   `(line, parameter)` pair for a uniform `(base point, direction)` pair);
2. the conclusion is transported contrapositively: `Pr[rej] ≤ δ` yields, by Theorem 4.1, a
   polynomial of total degree `m·d` within `2³⁰·δ`, which contradicts `2³¹·δ`-farness.

## The constants differ from BSVW's printed ones

Three hypotheses of `exists_bsvwLowDegreeTestConstant` are **stronger** than the ones quoted
above, and they propagate to `exists_claim81_lowDegreeTestConstant` and
`exists_claim81_lowDegreeTestConstant_of_codeFarness` (and from there to the low-degree
alternative of the general-`m` verifier):

| hypothesis | printed | here | reason |
| --- | --- | --- | --- |
| degree/field ratio | `3 * d ≤ \|F\|` | `5 * d ≤ \|F\|` | the Polishchuk–Spielman threshold used in the proof of BSVW Lemma 4.4 |
| farness | `4δ` (`8ε` for Claim 8.1) | `2³¹·δ` (`2³²·ε`) | `exists_lowDegreeAnalysis'` attains closeness `2³⁰·δ`, and the strict conclusion `δ < Pr[rej]` needs a farness constant strictly above `2³⁰` |
| index set | — | `\|Y\| ≤ \|F\|^m` | `Y` is an abstract index type for the `λ`-biased set, not literally a subset of `F^m` |

The `2³⁰` comes from Guruswami, Lin, Ren, Sun and Wu (GLRSW), *Almost Optimal Time Lower Bound
for Approximating Parameterized Clique, CSP, and More, under ETH*, not from BSVW: BSVW print no
correction schedule at all ("we repeat this process several times"), and GLRSW's written-out
schedule is anchored at `1/(2⁵⁰·m log\|F\|)` rather than at `δ`, which costs the extra rounds.
Whether BSVW's printed `4δ` is attainable is open; it is not known to be false.

`1 ≤ m` is automatic here (`m = n + 1`), BSVW's `direction w ≠ 0` follows from the hypothesis
`∀ y, direction y (pivot y) ≠ 0`, and `IsCanonicalLineSystem` is proved rather than assumed.

The other results of Appendix B are proved in this library in general ambient dimension:

* Lemma B.1 (the small-bias sets of Alon, Goldreich, Håstad and Peralta):
  `PCP.BGHSV04.finiteFieldSmallBias_polynomialEvaluation`, general `m`, bias `(m-1)/|F|`.
* Lemma B.3 (the Sampling Lemma):
  `PCP.BGHSV04.finiteFieldLineEventDensity_deviation_le_of_smallBias`, general `m`.
* Theorem B.4 itself: `PCP.BSVW03.exists_lowDegreeAnalysis'`, general `m`, with the constants
  tabulated above.

The case `m = 1` does not need Theorem B.4: in ambient dimension one the canonical "line" is the
whole domain and the line test is exact, which is what
`PCP.BGHSV04.lowDegreeDimensionOne_avg_distance_ge_of_univariate_farness` uses.  In ambient
dimension `≥ 2` Theorem B.4 is needed.

## Conventions

The paper's ambient dimension `m` is written `n + 1` here, so that the domain `Fin (n + 1) → F`
matches the definitions `canonicalLinePoint` and `canonicalLineCarrier`.  The `λ`-biased set `S` is
presented, as everywhere else in this library, as an indexed family
`direction : Y → (Fin (n + 1) → F)` satisfying `PCP.BGHSV04.finiteFieldSmallBias`; `pivot` selects,
for each direction, a coordinate on which it is nonzero, which is what makes the canonical
parametrization of `𝕃` well defined.

The universal constant is quantified as `∃ α : ℝ, 0 < α ∧ ∀ (F : Type) …`: `α` must not depend on
the field, since the Main Construct grows `|F|` with the circuit size while `α` stays fixed.  The
types are quantified in `Type` (universe `0`), where every field and index type used here lives.
-/

namespace PCP.BGHSV04
section

open PCP.RobustLTC
open PCP.ALMSS
open PCP.MRLowDegree
open scoped BigOperators

noncomputable section

/-- The paper's `log |F|` (all logarithms in the paper are base `2`). -/
def fieldBitSize (F : Type*) [Fintype F] : ℝ := Real.logb 2 (Fintype.card F)

/-- The rejection probability of the BSVW low-degree test `LDT_{S,d}^{f,g}`.

The test picks a canonical pseudorandom line `l` and a point parameter `t ∈ F`, uniformly and
independently, and rejects iff the supplied univariate polynomial `g l` disagrees with `f` at
`l(t)`. -/
def canonicalLineTestRejectionProb
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] {n : ℕ}
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (f : (Fin (n + 1) → F) → F)
    (g : canonicalLineCarrier (F := F) pivot → Polynomial F) : ℝ :=
  Probability.avg (fun line : canonicalLineCarrier (F := F) pivot =>
    Probability.eventProb (fun t : F =>
      (g line).eval t ≠ f (canonicalLinePoint direction pivot line t)))

/-- `f : F^n → F` is `μ`-far from every polynomial of total degree at most `D`. -/
def farFromTotalDegree
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (f : (Fin n → F) → F) (D : ℕ) (μ : ℝ) : Prop :=
  ∀ p : MvPolynomial (Fin n) F, p.totalDegree ≤ D →
    μ ≤ Probability.eventProb (fun x : Fin n → F => f x ≠ MvPolynomial.eval x p)

/-! ### Canonical lines as a BSVW `LineSystem`

`PCP.BSVW03` states the derandomized low-degree test for an abstract `PCP.BSVW03.LineSystem`: a type
of canonically parametrized lines, together with the parametrization `point`, its inverse `param`,
and the assignment `through` of a canonical representative to each `(basepoint, direction)` pair.

The canonical lines `canonicalLineCarrier` form such a system: `point` is `canonicalLinePoint`,
`param` is the pivot coordinate divided by the pivot coordinate of the direction, and `through`
slides a base point along its direction until the pivot coordinate vanishes.  This lets Theorem B.4
below be derived from `PCP.BSVW03.exists_lowDegreeAnalysis'`. -/

section CanonicalLineSystem

variable {F Y : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]

/-- The parameter of a point `z` on the canonical line `line`.  The base point of a canonical line
vanishes at the pivot coordinate, so the pivot coordinate of `z`, divided by that of the direction,
recovers the line parameter. -/
def canonicalLineParam {n : ℕ}
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (line : canonicalLineCarrier (F := F) pivot) (z : Fin (n + 1) → F) : F :=
  z (pivot line.1) / direction line.1 (pivot line.1)

/-- The canonical representative of the line through `x` in direction `direction y`: slide `x`
along the direction until its pivot coordinate vanishes. -/
def canonicalLineThrough {n : ℕ}
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (hdir : ∀ y : Y, direction y (pivot y) ≠ 0)
    (x : Fin (n + 1) → F) (y : Y) : canonicalLineCarrier (F := F) pivot :=
  ⟨y, ⟨x - (x (pivot y) / direction y (pivot y)) • direction y, by
      have hd := hdir y
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_eq_zero]
      field_simp⟩⟩

omit [Fintype F] [DecidableEq F] [Fintype Y] in
theorem canonicalLineParam_canonicalLinePoint {n : ℕ}
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (hdir : ∀ y : Y, direction y (pivot y) ≠ 0)
    (line : canonicalLineCarrier (F := F) pivot) (t : F) :
    canonicalLineParam direction pivot line (canonicalLinePoint direction pivot line t) = t := by
  have hd := hdir line.1
  have hb : line.2.1 (pivot line.1) = 0 := line.2.2
  simp only [canonicalLineParam, canonicalLinePoint, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hb,
    zero_add]
  field_simp

/-- **The canonical lines as a BSVW `LineSystem`**, with `point := canonicalLinePoint`,
`param := canonicalLineParam` and `through := canonicalLineThrough`. -/
def canonicalLineSystem {n : ℕ}
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (hdir : ∀ y : Y, direction y (pivot y) ≠ 0) :
    PCP.BSVW03.LineSystem direction where
  Line := canonicalLineCarrier (F := F) pivot
  through := canonicalLineThrough direction pivot hdir
  point := canonicalLinePoint direction pivot
  param := canonicalLineParam direction pivot
  param_point := canonicalLineParam_canonicalLinePoint direction pivot hdir
  point_affine := fun line => ⟨line.2.1, direction line.1, fun _ => rfl⟩
  point_through := by
    intro x y t
    refine ⟨t + x (pivot y) / direction y (pivot y), ?_⟩
    funext i
    simp only [canonicalLinePoint, canonicalLineThrough, PCP.BSVW03.linePoint, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- The canonical-line system is *canonical* in BSVW's sense: sliding the base point along its own
line does not change the representative. -/
theorem isCanonicalLineSystem_canonicalLineSystem {n : ℕ}
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (hdir : ∀ y : Y, direction y (pivot y) ≠ 0) :
    PCP.BSVW03.IsCanonicalLineSystem (canonicalLineSystem direction pivot hdir) := by
  intro x y t
  have hd := hdir y
  show canonicalLineThrough direction pivot hdir _ y = canonicalLineThrough direction pivot hdir x y
  simp only [canonicalLineThrough, Sigma.mk.injEq, heq_eq_eq, true_and, Subtype.mk.injEq]
  funext i
  simp only [PCP.BSVW03.linePoint, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

/-- The chart identifying `(canonical line, parameter)` pairs with `(base point, direction)`
pairs.  This is the change of variables that turns the average over canonical lines used by
`canonicalLineTestRejectionProb` into the uniform choice of `(x, y)` used by
`PCP.BSVW03.ldTestRejectionProb`. -/
def canonicalLineChartEquiv {n : ℕ}
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (hdir : ∀ y : Y, direction y (pivot y) ≠ 0) :
    canonicalLineCarrier (F := F) pivot × F ≃ ((Fin (n + 1) → F) × Y) where
  toFun p := (canonicalLinePoint direction pivot p.1 p.2, p.1.1)
  invFun q :=
    (canonicalLineThrough direction pivot hdir q.1 q.2,
      canonicalLineParam direction pivot (canonicalLineThrough direction pivot hdir q.1 q.2) q.1)
  left_inv := by
    rintro ⟨⟨y, b, hb⟩, t⟩
    have hd := hdir y
    have hparam : canonicalLineParam direction pivot
        (canonicalLineThrough direction pivot hdir
          (canonicalLinePoint direction pivot (⟨y, b, hb⟩ : canonicalLineCarrier (F := F) pivot) t)
          y)
        (canonicalLinePoint direction pivot (⟨y, b, hb⟩ : canonicalLineCarrier (F := F) pivot) t)
        = t := by
      simp only [canonicalLineParam, canonicalLineThrough, canonicalLinePoint, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, hb, zero_add]
      field_simp
    refine Prod.ext ?_ hparam
    simp only [canonicalLineThrough, canonicalLinePoint, Sigma.mk.injEq, heq_eq_eq, true_and,
      Subtype.mk.injEq]
    funext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hb, zero_add]
    field_simp
    ring
  right_inv := by
    rintro ⟨x, y⟩
    have hd := hdir y
    refine Prod.ext ?_ rfl
    funext i
    simp only [canonicalLinePoint, canonicalLineThrough, canonicalLineParam, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- **The two rejection probabilities agree.**  The canonical-line low-degree test of this component
is BSVW's `LDTest_S^{f,g}` run on `canonicalLineSystem`. -/
theorem canonicalLineTestRejectionProb_eq_ldTestRejectionProb {n : ℕ}
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (hdir : ∀ y : Y, direction y (pivot y) ≠ 0)
    (f : (Fin (n + 1) → F) → F)
    (g : canonicalLineCarrier (F := F) pivot → Polynomial F) :
    canonicalLineTestRejectionProb direction pivot f g =
      PCP.BSVW03.ldTestRejectionProb (canonicalLineSystem direction pivot hdir) f g := by
  classical
  unfold canonicalLineTestRejectionProb PCP.BSVW03.ldTestRejectionProb
  rw [← Probability.eventProb_prod_eq_avg_right
      (fun p : canonicalLineCarrier (F := F) pivot × F =>
        (g p.1).eval p.2 ≠ f (canonicalLinePoint direction pivot p.1 p.2))]
  refine Probability.eventProb_equiv (canonicalLineChartEquiv direction pivot hdir) _ _ ?_
  rintro ⟨⟨y, b, hb⟩, t⟩
  have hd := hdir y
  have hthrough : canonicalLineThrough direction pivot hdir
      (canonicalLinePoint direction pivot (⟨y, b, hb⟩ : canonicalLineCarrier (F := F) pivot) t) y
      = (⟨y, b, hb⟩ : canonicalLineCarrier (F := F) pivot) :=
    congrArg Prod.fst ((canonicalLineChartEquiv direction pivot hdir).left_inv (⟨y, b, hb⟩, t))
  have hparam : canonicalLineParam direction pivot
      (⟨y, b, hb⟩ : canonicalLineCarrier (F := F) pivot)
      (canonicalLinePoint direction pivot (⟨y, b, hb⟩ : canonicalLineCarrier (F := F) pivot) t)
      = t := canonicalLineParam_canonicalLinePoint direction pivot hdir _ t
  simp only [canonicalLineChartEquiv, Equiv.coe_fn_mk, PCP.BSVW03.lineReadback, canonicalLineSystem,
    hthrough, hparam]

end CanonicalLineSystem

/-- This component's `fieldBitSize` agrees with `PCP.BSVW03`'s. -/
theorem fieldBitSize_eq_bsvw (F : Type*) [Fintype F] :
    fieldBitSize F = PCP.BSVW03.fieldBitSize F := rfl

/-- `1 ≤ log₂|F|` for every finite field, since `|F| ≥ 2`. -/
theorem one_le_fieldBitSize (F : Type*) [Field F] [Fintype F] : (1 : ℝ) ≤ fieldBitSize F := by
  have hFcard2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hFcard2R : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hFcard2
  rw [fieldBitSize, Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
  simpa using hFcard2R

/-- **Theorem B.4** ([BSVW03], Theorem 4.1; quoted in Appendix B of [BGHSV04]), derived from
`PCP.BSVW03.exists_lowDegreeAnalysis_alpha`.

There is a universal constant `α > 0` such that whenever

* `5 * d ≤ |F|`,
* the ambient dimension satisfies `m ≤ α |F| / log |F|` (here `m = n + 1`),
* `direction` enumerates a `λ`-biased subset of `F^m` with `λ ≤ α / (m log |F|)`,
* the direction index set is no larger than the ambient space, `|Y| ≤ |F|^m`,
* `δ ≤ α`, and
* `f` is `2³¹·δ`-far from every polynomial of total degree at most `m d`,

the test `LDT_{S,d}^{f,g}` rejects with probability strictly greater than `δ`, for every
lines-oracle `g` mapping each canonical line to a univariate polynomial of degree at most `d`.

### Departures from BSVW's printed constants

Three hypotheses are stronger than the ones printed in the paper, each coming from the proof of
`PCP.BSVW03.exists_lowDegreeAnalysis'`:

* `5 * d ≤ |F|` instead of `3 * d ≤ |F|`: the Polishchuk–Spielman step used in BSVW's Lemma 4.4
  is applied at its `5·d` threshold.
* `2³¹·δ`-farness instead of `4δ`-farness: `exists_lowDegreeAnalysis'` concludes closeness
  `2³⁰·δ`, not BSVW's printed `4δ`, because GLRSW's correction schedule (the only written-out
  schedule; BSVW print none) is anchored at `1/(2⁵⁰·m log|F|)` rather than at `δ`.  Since the
  conclusion here is the strict inequality `δ < Pr[rej]`, the farness constant must be strictly
  larger than `2³⁰`; we take `2³¹`.  Whether BSVW's `4δ` is attainable is open; this proof does
  not attain it.
* `|Y| ≤ |F|^m`: an additional hypothesis, needed because `Y` is an abstract index type for the
  `λ`-biased set rather than a subset of `F^m`.

`1 ≤ m` is automatic (`m = n + 1`), and BSVW's `direction w ≠ 0` follows from the hypothesis
`∀ y, direction y (pivot y) ≠ 0`; `IsCanonicalLineSystem` is proved
(`isCanonicalLineSystem_canonicalLineSystem`) rather than assumed. -/
theorem exists_bsvwLowDegreeTestConstant :
    ∃ α : ℝ, 0 < α ∧
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
        (Y : Type) [Fintype Y] [Nonempty Y]
        (n d : ℕ) (lambda δ : ℝ)
        (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
        (f : (Fin (n + 1) → F) → F)
        (g : canonicalLineCarrier (F := F) pivot → Polynomial F),
        (∀ y : Y, direction y (pivot y) ≠ 0) →
        5 * d ≤ Fintype.card F →
        ((n : ℝ) + 1) ≤ α * (Fintype.card F : ℝ) / fieldBitSize F →
        0 ≤ lambda →
        finiteFieldSmallBias (F := F) direction lambda →
        lambda ≤ α / (((n : ℝ) + 1) * fieldBitSize F) →
        (Fintype.card Y : ℝ) ≤ (Fintype.card F : ℝ) ^ (n + 1) →
        0 < δ →
        δ ≤ α →
        (∀ line : canonicalLineCarrier (F := F) pivot, (g line).natDegree ≤ d) →
        farFromTotalDegree f ((n + 1) * d) (2 ^ 31 * δ) →
        δ < canonicalLineTestRejectionProb direction pivot f g := by
  obtain ⟨α, hα, hLDA⟩ := PCP.BSVW03.exists_lowDegreeAnalysis_alpha
  refine ⟨α, hα, ?_⟩
  intro F _ _ _ Y _ _ n d lambda δ direction pivot f g hdir hd hdim hlambda0 hbias hlambda hcardY
    hδ0 hδα hdeg hfar
  by_contra hcon
  rw [not_lt] at hcon
  have hbits : (1 : ℝ) ≤ fieldBitSize F := one_le_fieldBitSize F
  have hbpos : (0 : ℝ) < fieldBitSize F := by linarith
  -- BSVW's nondegeneracy hypothesis follows from the pivot hypothesis.
  have hdirne : ∀ w : Y, direction w ≠ 0 := by
    intro w hw
    exact hdir w (by rw [hw]; rfl)
  -- The dimension hypothesis without the division.
  have hFbig : (((n + 1 : ℕ) : ℝ) * PCP.BSVW03.fieldBitSize F) ≤ α * (Fintype.card F : ℝ) := by
    rw [← fieldBitSize_eq_bsvw]
    have := (le_div_iff₀ hbpos).mp hdim
    push_cast
    linarith
  have hlam : lambda ≤ α / (((n + 1 : ℕ) : ℝ) * PCP.BSVW03.fieldBitSize F) := by
    rw [← fieldBitSize_eq_bsvw]
    push_cast
    exact hlambda
  -- The rejection probability on BSVW's line system.
  have hrej :
      PCP.BSVW03.ldTestRejectionProb (canonicalLineSystem direction pivot hdir) f g ≤ δ := by
    rw [← canonicalLineTestRejectionProb_eq_ldTestRejectionProb direction pivot hdir f g]
    exact hcon
  obtain ⟨P, hPdeg, hPclose⟩ :=
    hLDA F Y (n + 1) d lambda δ direction (canonicalLineSystem direction pivot hdir) f g
      (isCanonicalLineSystem_canonicalLineSystem direction pivot hdir) hdirne (Nat.le_add_left 1 n)
      hd hdeg hFbig hlambda0 hbias hlam hcardY hδ0 hδα hrej
  have hfarP := hfar P hPdeg
  norm_num at hfarP hPclose
  linarith

/-- The `bestPoly` (closest degree-`d` univariate polynomial on each line) instantiation of the
lines-oracle turns the rejection probability of `LDT_{S,d}^{f,g}` into the average, over
canonical lines, of the distance from the line restriction of `f` to the degree-`d` code.

This is the form in which §8.1 of the paper uses Theorem B.4 ("the probability that
`LDT^{A, A_lines}` rejects … equals `E_L[Δ(A|_L, A_lines(L))]`"), and it is the exact general-`m`
analogue of the `m = 1` statement
`lowDegreeDimensionOne_avg_distance_ge_of_univariate_farness`. -/
theorem canonicalLineTestRejectionProb_bestPoly_eq_avg_distanceToCode
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] {n d : ℕ}
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (f : (Fin (n + 1) → F) → F) :
    canonicalLineTestRejectionProb direction pivot f
        (fun line => bestPoly (fun t => f (canonicalLinePoint direction pivot line t)) d) =
      Probability.avg (fun line : canonicalLineCarrier (F := F) pivot =>
        distanceToCode
          {v : F → F | lowDegreeLineAccepts d v}
          (fun t => f (canonicalLinePoint direction pivot line t))) := by
  unfold canonicalLineTestRejectionProb
  symm
  apply Probability.avg_eq_of_const
  intro line
  exact canonicalLineDistance_eq_bestPoly_rejection direction pivot line f

/-- Perfect completeness of the canonical-line low-degree test in general ambient dimension: if
`A` is the evaluation of a polynomial of total degree at most `d`, every canonical line
restriction is a univariate polynomial of degree at most `d`, so the expected line distance is
`0`.

This checks the degree conventions of Theorem B.4 and Claim 8.1: the line degree parameter of the
test is `d`, matching the total degree of the correct assignment polynomial (§6.4 of the paper
takes `d = m·2^h` while the assignment polynomials have individual degree `< 2^h` in each of the
`m` variables, hence total degree `< d`), whereas the degree in the soundness hypothesis is the
larger `m·d`. -/
theorem avg_canonicalLine_distanceToCode_eq_zero_of_totalDegree_le
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [Nonempty Y] {n d : ℕ}
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (p : MvPolynomial (Fin (n + 1)) F) (hp : p.totalDegree ≤ d) :
    Probability.avg (fun line : canonicalLineCarrier (F := F) pivot =>
        distanceToCode
          {v : F → F | lowDegreeLineAccepts d v}
          (fun t => MvPolynomial.aeval (canonicalLinePoint direction pivot line t) p)) = 0 := by
  let : Nonempty (canonicalLineCarrier (F := F) pivot) := by
    obtain ⟨y⟩ := (inferInstance : Nonempty Y)
    exact ⟨⟨y, ⟨0, by simp⟩⟩⟩
  have hzero : ∀ line : canonicalLineCarrier (F := F) pivot,
      distanceToCode
          {v : F → F | lowDegreeLineAccepts d v}
          (fun t => MvPolynomial.aeval (canonicalLinePoint direction pivot line t) p) = 0 := by
    intro line
    refine le_antisymm ?_ (distanceToCode_nonneg _ _)
    have hmem :
        (fun t : F => MvPolynomial.aeval (canonicalLinePoint direction pivot line t) p) ∈
          {v : F → F | lowDegreeLineAccepts d v} :=
      lowDegreeLineAccepts_canonicalLineRestriction direction pivot line p hp
    have hle := distanceToCode_le (C := {v : F → F | lowDegreeLineAccepts d v})
      (r := fun t : F => MvPolynomial.aeval (canonicalLinePoint direction pivot line t) p) hmem
    simpa [relativeDistance] using hle
  calc
    Probability.avg (fun line : canonicalLineCarrier (F := F) pivot =>
        distanceToCode
          {v : F → F | lowDegreeLineAccepts d v}
          (fun t => MvPolynomial.aeval (canonicalLinePoint direction pivot line t) p)) =
        Probability.avg (fun _ : canonicalLineCarrier (F := F) pivot => (0 : ℝ)) := by
      exact Probability.avg_eq_of_const hzero
    _ = 0 := Probability.avg_const 0

/-! ### Claim 8.1 in general ambient dimension

§8.1 of the paper states

> **Claim 8.1**  The following holds for all sufficiently small `ε > 0`.  If `A : F^m → F` is
> `8ε`-far from every polynomial of degree `md`, then the expected distance of `A` from
> satisfying the Low-Degree Test with degree parameter `d` is at least `2ε`.

and its proof is: the per-line distance to the degree-`d` code is `Δ(A|_L, A_lines(L))` for the
maximum-agreement lines-oracle `A_lines`, so the expected distance equals the rejection probability
of `LDT^{A, A_lines}`, which Theorem B.4 bounds below by `2ε` (taking B.4's `δ = 2ε`).

The `m = 1` case of this claim is `lowDegreeDimensionOne_avg_distance_ge_of_univariate_farness`,
which is proved directly: in ambient dimension one the canonical line is the whole domain, so no
low-degree test is involved and Theorem B.4 is not needed.  The statement below is the
general-dimension claim, derived from Theorem B.4.

**Constants.**  The claim's printed farness premise is `8ε`, which is B.4's printed `4δ` at
`δ = 2ε`.  Since `exists_bsvwLowDegreeTestConstant` needs `2³¹·δ`-farness, the premise here is
`2³² · ε`; likewise `3 * d ≤ |F|` becomes `5 * d ≤ |F|` and the bound `|Y| ≤ |F|^m` is added.  All
three come from B.4; see its docstring. -/
/-- **Claim 8.1 in general ambient dimension.**  There is `α > 0` such that, under the hypotheses of
`exists_bsvwLowDegreeTestConstant` with `δ = 2ε` (in particular `2ε ≤ α`), if `A` is
`2³²·ε`-far from every polynomial of total degree at most `(n+1)·d`, then the average over
canonical lines of the distance of `A` restricted to the line from degree-`d` polynomials is at
least `2ε`. -/
theorem exists_claim81_lowDegreeTestConstant :
    ∃ α : ℝ, 0 < α ∧
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
        (Y : Type) [Fintype Y] [Nonempty Y]
        (n d : ℕ) (lambda ε : ℝ)
        (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
        (A : (Fin (n + 1) → F) → F),
        (∀ y : Y, direction y (pivot y) ≠ 0) →
        5 * d ≤ Fintype.card F →
        ((n : ℝ) + 1) ≤ α * (Fintype.card F : ℝ) / fieldBitSize F →
        0 ≤ lambda →
        finiteFieldSmallBias (F := F) direction lambda →
        lambda ≤ α / (((n : ℝ) + 1) * fieldBitSize F) →
        (Fintype.card Y : ℝ) ≤ (Fintype.card F : ℝ) ^ (n + 1) →
        0 < ε →
        2 * ε ≤ α →
        farFromTotalDegree A ((n + 1) * d) (2 ^ 32 * ε) →
        2 * ε ≤
          Probability.avg (fun line : canonicalLineCarrier (F := F) pivot =>
            distanceToCode
              {v : F → F | lowDegreeLineAccepts d v}
              (fun t => A (canonicalLinePoint direction pivot line t))) := by
  obtain ⟨α, hα, hB4⟩ := exists_bsvwLowDegreeTestConstant
  refine ⟨α, hα, ?_⟩
  intro F _ _ _ Y _ _ n d lambda ε direction pivot A hdir hd hdim hlambda0 hbias hlambda hcardY hε
    hεα hfar
  have hfar' : farFromTotalDegree A ((n + 1) * d) (2 ^ 31 * (2 * ε)) := by
    have hmul : (2 : ℝ) ^ 31 * (2 * ε) = 2 ^ 32 * ε := by ring
    rw [hmul]
    exact hfar
  have hstrict :=
    hB4 F Y n d lambda (2 * ε) direction pivot A
      (fun line => bestPoly (fun t => A (canonicalLinePoint direction pivot line t)) d)
      hdir hd hdim hlambda0 hbias hlambda hcardY (by linarith) hεα
      (fun line => bestPoly_natDegree_le _ d) hfar'
  rw [canonicalLineTestRejectionProb_bestPoly_eq_avg_distanceToCode] at hstrict
  exact hstrict.le

/-! ### Farness stated as distance to the bounded-total-degree code

In the soundness analysis of §8.2 the low-degree alternative comes as a code distance:
`lowDegreeAlternative_or_correctedTables` is a trichotomy over
`distanceToCode {v | ∃ Q, Q.totalDegree ≤ D ∧ v = eval · Q}`, stated in general ambient dimension,
and `bundledPhysicalShort_sixWayCase_of_common` passes that disjunct on unchanged.

In ambient dimension one the step from that code distance to the pointwise farness premise is
`boundedMvPolynomialCode_far_implies_univariateFarness`, which has to lift a univariate `p` into
`MvPolynomial (Fin 1) F` first.  In general ambient dimension no lift is needed: the code is
already the multivariate one, and code distance unfolds directly into `farFromTotalDegree`. -/
/-- A code-distance lower bound `μ ≤ distanceToCode {degree ≤ D polynomials} f` gives
`farFromTotalDegree f D μ`. -/
theorem farFromTotalDegree_of_distanceToCode_ge
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n D : ℕ} {μ : ℝ}
    (f : (Fin n → F) → F)
    (hfar : μ ≤
      distanceToCode
        {v : (Fin n → F) → F |
          ∃ Q : MvPolynomial (Fin n) F,
            Q.totalDegree ≤ D ∧ v = fun x => MvPolynomial.eval x Q} f) :
    farFromTotalDegree f D μ := by
  classical
  intro p hp
  have hcode : (fun x : Fin n → F => MvPolynomial.eval x p) ∈
      {v : (Fin n → F) → F |
        ∃ Q : MvPolynomial (Fin n) F,
          Q.totalDegree ≤ D ∧ v = fun x => MvPolynomial.eval x Q} := ⟨p, hp, rfl⟩
  have hdist := distanceToCode_le (r := f) hcode
  have hrel :
      relativeDistance f (fun x : Fin n → F => MvPolynomial.eval x p) =
        Probability.eventProb (fun x : Fin n → F => f x ≠ MvPolynomial.eval x p) := by
    unfold relativeDistance hammingDistance
    rw [Probability.eventProb_eq_filter_card_div]
    simp
  rw [← hrel]
  exact hfar.trans hdist

/-- Conversely, the distance of `f` from the bounded-total-degree code is at least `μ` whenever
`farFromTotalDegree f D μ` holds.

Together with `farFromTotalDegree_of_distanceToCode_ge`, this identifies the code-distance form used
in the soundness analysis of Lemma 8.8 with the pointwise form used by Theorem B.4. -/
theorem distanceToCode_ge_of_farFromTotalDegree
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n D : ℕ} {μ : ℝ}
    (f : (Fin n → F) → F)
    (hfar : farFromTotalDegree f D μ) :
    μ ≤
      distanceToCode
        {v : (Fin n → F) → F |
          ∃ Q : MvPolynomial (Fin n) F,
            Q.totalDegree ≤ D ∧ v = fun x => MvPolynomial.eval x Q} f := by
  classical
  let C : Set ((Fin n → F) → F) :=
    {v | ∃ Q : MvPolynomial (Fin n) F,
      Q.totalDegree ≤ D ∧ v = fun x => MvPolynomial.eval x Q}
  have hC : C.Nonempty := by
    refine ⟨fun _ => 0, 0, by simp, ?_⟩
    funext x
    simp
  obtain ⟨c, hc, hclosest⟩ :=
    Proximity.exists_closest_word (C := C) (r := f) hC
  rcases hc with ⟨Q, hQ, rfl⟩
  rw [hclosest]
  have hQfar := hfar Q hQ
  unfold relativeDistance hammingDistance
  rw [Probability.eventProb_eq_filter_card_div] at hQfar
  simpa [ne_comm] using hQfar

/-- **Claim 8.1 in general ambient dimension, with farness given as a code distance.**

The general-dimension counterpart of the two `m = 1` steps
`boundedMvPolynomialCode_far_implies_univariateFarness` and
`lowDegreeDimensionOne_avg_distance_ge_of_univariate_farness`.

Two differences from the `m = 1` version:

* the degree bound in the farness premise is the multivariate total degree `(n+1)·d`, not the
  line degree `d` (for `m = 1` these coincide);
* the conclusion is `2ε`, not `8ε`.  In ambient dimension one the canonical line is the whole
  domain, so the line distance equals the global distance and nothing is lost; in ambient
  dimension `≥ 2` the low-degree test only samples lines.

The farness premise is `2³²·ε` rather than the paper's `8ε`, `3 * d ≤ |F|` is `5 * d ≤ |F|`, and
`|Y| ≤ |F|^m` is added; all three come from `exists_bsvwLowDegreeTestConstant`, whose docstring
explains each. -/
theorem exists_claim81_lowDegreeTestConstant_of_codeFarness :
    ∃ α : ℝ, 0 < α ∧
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
        (Y : Type) [Fintype Y] [Nonempty Y]
        (n d : ℕ) (lambda ε : ℝ)
        (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
        (A : (Fin (n + 1) → F) → F),
        (∀ y : Y, direction y (pivot y) ≠ 0) →
        5 * d ≤ Fintype.card F →
        ((n : ℝ) + 1) ≤ α * (Fintype.card F : ℝ) / fieldBitSize F →
        0 ≤ lambda →
        finiteFieldSmallBias (F := F) direction lambda →
        lambda ≤ α / (((n : ℝ) + 1) * fieldBitSize F) →
        (Fintype.card Y : ℝ) ≤ (Fintype.card F : ℝ) ^ (n + 1) →
        0 < ε →
        2 * ε ≤ α →
        (2 ^ 32 * ε : ℝ) ≤
          distanceToCode
            {v : (Fin (n + 1) → F) → F |
              ∃ Q : MvPolynomial (Fin (n + 1)) F,
                Q.totalDegree ≤ (n + 1) * d ∧ v = fun x => MvPolynomial.eval x Q} A →
        2 * ε ≤
          Probability.avg (fun line : canonicalLineCarrier (F := F) pivot =>
            distanceToCode
              {v : F → F | lowDegreeLineAccepts d v}
              (fun t => A (canonicalLinePoint direction pivot line t))) := by
  obtain ⟨α, hα, hclaim⟩ := exists_claim81_lowDegreeTestConstant
  refine ⟨α, hα, ?_⟩
  intro F _ _ _ Y _ _ n d lambda ε direction pivot A hdir hd hdim hlambda0 hbias hlambda hcardY hε
    hεα hcodefar
  exact hclaim F Y n d lambda ε direction pivot A hdir hd hdim hlambda0 hbias hlambda hcardY hε hεα
    (farFromTotalDegree_of_distanceToCode_ge A hcodefar)

end

end
end PCP.BGHSV04
