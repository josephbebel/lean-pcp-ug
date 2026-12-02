import PCP.BSVW03.LowDegree.LineSampling
import PCP.BSVW03.LowDegree.Test
import PCP.BenSassonSudan.Bivariate.Testing
import Probability.Average.Fubini

/-!
# BSVW §4.4 item 3 — the plane / bivariate core

This file develops the plane-and-bivariate reduction that BSVW's proof sketch of **Lemma 4.4**
names as item 3:

> Thus we only need to show that on two random lines `ℓ_{x,y}` and `ℓ_{x,z}` with directions
> `y, z ∈ S` and common origin `x`, the polynomials given by `f_𝕃` agree at their origin with
> overwhelming probability.  As in [3], we prove this by a reduction to bivariate low degree
> testing.  We use Lemma 4.3 to argue that with overwhelming probability, `f` agrees with
> `f_𝕃(ℓ_{w,y})` and `f_𝕃(ℓ_{w,z})` at most points `w` on the lines `ℓ_{x,y}` and `ℓ_{x,z}` and at
> most points `w` on the affine plane `{x + a y + b z : a, b ∈ 𝔽}`.  This enables us to then apply
> the bivariate testing theorem of [6, 30] to deduce that the two line polynomials agree at the
> origin of this plane.

## Where the detailed argument comes from

BSVW03 gives only a Proof Sketch of Lemma 4.4.  The detailed argument is Appendix A.3 of

> Guruswami, Lin, Ren, Sun, Wu, *Almost Optimal Time Lower Bound for Approximating Parameterized
> Clique, CSP, and More, under ETH*, ECCC TR24-075 rev. 1,

whose Lemma A.8 is BSVW's Lemma 4.4 and which says outright that it "follows the sketch outlined in
[BSSVW03]".  GLRSW work with *parallel* functions `f : 𝔽^m → 𝔽^t`; **everything in this file is the
`t = 1` specialization**, which is exactly BSVW's setting, so all component indexing is dropped and
their `R₁,…,R_t` collapse to a single `R`.  Parameter dictionary: their `γ` is BSVW's `δ'`, their
`δ/γ` is BSVW's `γ`.

## The bivariate testing theorem, and the degree constant

The Polishchuk–Spielman bivariate theorem
`PCP.BenSassonSudan.polishchukSpielman_bivariateTheorem`
(module `PCP.BenSassonSudan.Bivariate.Testing`) is stated for evaluation on a **product set**
`A × B` of `Finset F`s.  There is *no* domain
mismatch with the affine plane: instantiating `A = B = (Finset.univ : Finset F)` makes
`A × B = 𝔽 × 𝔽`, which under the parametrization `(a, b) ↦ x + a·u + b·v` (`planePoint` below) is
exactly the affine plane.  `planeCoordEquiv` records that bijection and
`exists_planeCommonPolynomial` carries out the instantiation.

Two versions of the argument, with two different degree hypotheses, appear below, and the
difference is real:

* the **packaged** theorem needs `2·(d/|A| + e/|B| + γ) < 1`, i.e. `4d/|𝔽| + 2γ < 1`; with the
  `1/100` plane-disagreement bound one must take `γ > 1/10`, which forces
  `5 * d ≤ Fintype.card F`.  `psThreshold_of_five_mul_le` proves that threshold and
  `exists_planeCommonPolynomial` is proved under it.
* GLRSW instead use the two **underlying** PS lemmas, both internals of the same file —
  `PCP.BenSassonSudan.ps_exists_bivariate_mismatch_locator_exact` ([PS94, Lemma 3]) and
  `PCP.BenSassonSudan.ps_global_resultant_divisibility` ([PS94, Lemma 8]).  With locator
  parameter `γ ≈ 1/10` the divisibility threshold `d/|A| + e/|B| + u/|A| + v/|B| < 1` becomes
  `2d/|𝔽| + 2/10 < 1`, which the paper's own `3 * d ≤ Fintype.card F` satisfies.
  `psDivisibilityThreshold_of_three_mul_le` proves this, and
  `exists_planeCommonPolynomial_of_three_mul` carries out the whole chain.

So the sharp version keeps BSVW's `d ≤ |𝔽|/3`; only the shortcut through the packaged theorem costs
`d ≤ |𝔽|/5`.  BSVW state that they do not try to optimize constants.

**Both degree hypotheses are available for the main theorem.**
`eventProb_originDisagreement_le` runs at `5·d ≤ |𝔽|` through the packaged theorem, and
`eventProb_originDisagreement_le_of_three_mul` — same statement, same conclusion — runs at BSVW's
literal `3·d ≤ |𝔽|` through the sharp version.  The `5·d` chain (`eventProb_badRow_le`,
`eventProb_badColumn_le`, `eventProb_slice{Fst,Snd}_ne_f_le`,
`forall_lineReadback_eq_of_closest`) uses the *probabilistic* `2γ²` output of
`exists_planeCommonPolynomial`; the `3·d` chain uses instead the *structural* output of
`exists_planeCommonPolynomial_of_three_mul` — whole rows and columns, at least `9/10` of each, on
which `Q` **is** the readback — which makes `eventProb_bad{Row,Column}_le` unnecessary and moves
the bad-row fraction from `5/288` to `1/10`.  The one place that costs anything is the closest-
oracle rigidity margin `2·θ + d/|𝔽| < 1`, which goes from `2·(5/288+1/200) + 1/5 ≈ 0.245` to
`2·(1/10+1/200) + 1/3 ≈ 0.543` — still comfortably under `1`
(`rigidity_margin_of_three_mul`).  Claim A.10 mentions no degree, so
`eventProb_claimA10_failure_le` and the `2⁴⁰·γ·(1/|𝔽|+λ)` bound are shared verbatim.  The `5·d`
version is the one used in the module `PCP.BSVW03.LowDegree.Lemma44`.

## `f_𝕃` must really be the closest-polynomial oracle

GLRSW's punchline (13) reads "`R(0,0) = C(0,0)` assuming Items (a) to (d)".  Taken literally that
is **false**, and the counterexample is recorded in the docstring of `IsClosestPolynomialOracle`
below: an oracle that is correct on every line but one still satisfies all four items of Claim
A.10 at the corrupted plane.  Their proof in fact uses that `f_𝕃(ℓ)` is the *closest* degree-`d`
polynomial to `f|_ℓ`, which is how BSVW define `f_𝕃`.  This file therefore carries that
definitional property of the input oracle as the predicate `IsClosestPolynomialOracle`, in exactly
the way `IsCanonicalLineSystem` carries the canonicity of the input line system.

## Map of the argument

| link | content |
| --- | --- |
| (a) | plane vocabulary; rows and columns of a plane are lines |
| (a') | the plane-coordinate bijection `𝔽 × 𝔽 ≃ univ × univ` used for PS |
| (b) | plane density is the average of its row (resp. column) densities |
| (b') | the Sampling Lemma 4.3 restated in `linePoint` form |
| (c) | `exists_param_affine` / `exists_linePoly`: plane row and column readbacks are polynomials of degree `≤ d` |
| (c') | `rowAssembly` / `colAssembly`: Lagrange assembly into bivariate polynomials of the PS bidegrees |
| (c'') | `exists_planeRowAssembly` / `exists_planeColAssembly` on a concrete plane |
| A.10(a),(b) | `claimA10_line_failure_le`, `lineDensity_failure_le`: the two line events, from the Sampling Lemma |
| A.10 `B̄` | `avg_lineDisagreementDensity_eq`, `eventProb_planeBadSet_le`: Markov for the plane bad set (uses `IsCanonicalLineSystem`) |
| A.10(c),(d) | `planeRow/ColDisagreementDensity_le(_add)`: the plane events |
| (14) | `eventProb_rowColDisagree_le(_add)`: the union bound on `Pr[R ≠ C]` |
| A.10 | `eventProb_claimA10_failure_le`: the four events union-bounded by `2⁴⁰·γ·(1/|𝔽|+λ)` |
| (d) | `exists_planeCommonPolynomial`: PS on the plane, at `5·d ≤ |𝔽|` |
| (d') | `exists_gridCommonPolynomial_of_three_mul` / `exists_planeCommonPolynomial_of_three_mul`: the PS lemmas used directly, at `3·d ≤ |𝔽|` |
| rigidity | slices, univariate rigidity, slice rigidity |
| (e) | `lineReadback_origin_eq_of_common`: the origin punchline |
| counting | `eventProb_badColumn_le` / `eventProb_badRow_le`: all but `5c/4` of columns (rows) of `Q` agree identically |
| slices | `eventProb_sliceFst/Snd_ne_f_le`: `Q`'s two boundary slices are `5/288 + 1/200`-close to `f` |
| coords | `exists_lineCoordAffine` / `exists_comp_affine`: the plane coordinate is an invertible affine reparametrization of the canonical one (needs `direction y ≠ 0`) |
| closest | `forall_lineReadback_eq_of_closest`: closest-ness pins the boundary readback to `Q` |
| boundary | `forall_boundary_eq_of_planeCommon` |
| (13) | `lineReadback_origin_eq_of_claimA10`: the good-event implication |
| main | `eventProb_originDisagreement_le`, at `5·d ≤ |𝔽|` |
| counting' | `eventProb_not_le_one_sub_card_div`, `eventProb_not_le_one_div_ten_of_card_ge`: the `9/10` row/column count as a `1/10` failure probability |
| slices' | `eventProb_slice{Fst,Snd}_ne_f_le_of_mem`: the boundary slices are `1/10 + 1/200`-close to `f` |
| closest' | `forall_lineReadback_eq_of_closest_of_margin` (+ `rigidity_margin_of_three_mul`): closest-ness with the rigidity margin `2·θ + d/|𝔽| < 1` left free |
| boundary' | `forall_boundary_eq_of_planeCommon_of_three_mul` |
| (13') | `lineReadback_origin_eq_of_claimA10_of_three_mul` |
| main' | `eventProb_originDisagreement_le_of_three_mul`, at BSVW's `3·d ≤ |𝔽|` |

Polishchuk–Spielman is applied as a theorem, not assumed; `IsCanonicalLineSystem`,
`IsClosestPolynomialOracle` and the nondegeneracy `direction w ≠ 0` are definitional properties of
the input line system, oracle and direction set.
-/

namespace PCP.BSVW03
section

open DHK
open scoped BigOperators
open Probability Codes

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

/-! ## (a) Plane vocabulary

The affine plane through `x` spanned by the directions `u` and `v` is
`{x + a·u + b·v : a, b ∈ 𝔽}` (BSVW03, proof sketch of Lemma 4.4). -/

/-- The point of the affine plane through `x` spanned by `u, v` with coordinates `(a, b)`. -/
def planePoint {m : ℕ} (x u v : Fin m → F) (a b : F) : Fin m → F := x + a • u + b • v

omit [Fintype F] in
@[simp] theorem planePoint_zero_zero {m : ℕ} (x u v : Fin m → F) :
    planePoint x u v 0 0 = x := by
  simp [planePoint]

omit [Fintype F] in
/-- **Rows of a plane are lines.**  Fixing the first coordinate `a`, the plane point traverses the
line through `x + a·u` in direction `v`. -/
theorem planePoint_eq_linePoint_row {m : ℕ} (x u v : Fin m → F) (a b : F) :
    planePoint x u v a b = linePoint (x + a • u) v b := rfl

omit [Fintype F] in
/-- **Columns of a plane are lines.**  Fixing the second coordinate `b`, the plane point traverses
the line through `x + b·v` in direction `u`. -/
theorem planePoint_eq_linePoint_col {m : ℕ} (x u v : Fin m → F) (a b : F) :
    planePoint x u v a b = linePoint (x + b • v) u a := by
  simp only [planePoint, linePoint]
  abel

omit [Fintype F] in
/-- Column `0` of the plane is the line `ℓ_{x,u}`. -/
@[simp] theorem planePoint_snd_zero {m : ℕ} (x u v : Fin m → F) (a : F) :
    planePoint x u v a 0 = linePoint x u a := by
  simp [planePoint, linePoint]

omit [Fintype F] in
/-- Row `0` of the plane is the line `ℓ_{x,v}`. -/
@[simp] theorem planePoint_fst_zero {m : ℕ} (x u v : Fin m → F) (b : F) :
    planePoint x u v 0 b = linePoint x v b := by
  simp [planePoint, linePoint]

/-! ### (a') The plane-coordinate bijection used to instantiate Polishchuk–Spielman

`PCP.BenSassonSudan.psBivariateEval A B P` evaluates on the subtype `A × B` for `Finset`s `A B : Finset F`.
Taking `A = B = Finset.univ` the carrier is `{a // a ∈ univ} × {b // b ∈ univ}`, which is `𝔽 × 𝔽`;
composing with `planePoint x u v` gives exactly the affine plane. -/

/-- `{a // a ∈ (univ : Finset F)} ≃ F`. -/
def univCoordEquiv (F : Type*) [Fintype F] : {a : F // a ∈ (Finset.univ : Finset F)} ≃ F where
  toFun a := a.1
  invFun a := ⟨a, Finset.mem_univ a⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The plane coordinates `𝔽 × 𝔽` are the Polishchuk–Spielman product carrier at
`A = B = Finset.univ`. -/
def planeCoordEquiv (F : Type*) [Fintype F] :
    ({a : F // a ∈ (Finset.univ : Finset F)} × {b : F // b ∈ (Finset.univ : Finset F)}) ≃ F × F :=
  (univCoordEquiv F).prodCongr (univCoordEquiv F)

@[simp] theorem planeCoordEquiv_apply (F : Type*) [Fintype F]
    (p : {a : F // a ∈ (Finset.univ : Finset F)} × {b : F // b ∈ (Finset.univ : Finset F)}) :
    planeCoordEquiv F p = (p.1.1, p.2.1) := rfl

/-! ## (b) Densities on lines and planes, and the Sampling-Lemma instantiation

`PCP.BGHSV04.finiteFieldLineEventDensity` is the density used by Lemma 4.3; it is phrased through
`subfieldLineMap`, which for `K = F` is just scalar multiplication.  `lineEventDensity` below is
the same quantity phrased through `linePoint`, which is the form the plane needs. -/

section Density

variable [DecidableEq F]

omit [Fintype F] [DecidableEq F] in
/-- For `K = F` the subfield line map is scalar multiplication, so it parametrizes `linePoint`. -/
theorem subfieldLineMap_self_apply {m : ℕ} (w : Fin m → F) (t : F) :
    PCP.MRLowDegree.subfieldLineMap (K := F) (F := F) m w t = t • w := by
  funext i
  simp [PCP.MRLowDegree.subfieldLineMap]

/-- The density of an event `B` on the line `ℓ_{x,u}`. -/
def lineEventDensity {m : ℕ} (B : (Fin m → F) → Prop) (x u : Fin m → F) : ℝ :=
  Probability.avg (fun t : F => Agreement.propIndicator (B (linePoint x u t)))

/-- The density of an event `B` on the affine plane `{x + a·u + b·v : a, b ∈ 𝔽}`. -/
def planeEventDensity {m : ℕ} (B : (Fin m → F) → Prop) (x u v : Fin m → F) : ℝ :=
  Probability.avg (fun p : F × F => Agreement.propIndicator (B (planePoint x u v p.1 p.2)))

variable {Y : Type*} [Fintype Y] [Nonempty Y]

omit [DecidableEq F] [Fintype Y] [Nonempty Y] in
/-- `lineEventDensity` is Lemma 4.3's `finiteFieldLineEventDensity`, re-phrased through
`linePoint`. -/
theorem lineEventDensity_eq_finiteFieldLineEventDensity {m : ℕ}
    (B : (Fin m → F) → Prop) (direction : Y → (Fin m → F)) (y : Y) (x : Fin m → F) :
    lineEventDensity B x (direction y) =
      PCP.BGHSV04.finiteFieldLineEventDensity (F := F) B direction (y, x) := by
  unfold lineEventDensity PCP.BGHSV04.finiteFieldLineEventDensity
  refine Probability.avg_eq_of_const fun t => ?_
  rw [subfieldLineMap_self_apply]
  rfl

omit [DecidableEq F] in
/-- **The plane density is the average of its row densities.**  Rows are the lines in direction
`v` through the points `x + a·u`. -/
theorem planeEventDensity_eq_avg_row {m : ℕ} (B : (Fin m → F) → Prop) (x u v : Fin m → F) :
    planeEventDensity B x u v = Probability.avg (fun a : F => lineEventDensity B (x + a • u) v) := by
  unfold planeEventDensity lineEventDensity
  exact Probability.avg_prod_eq_avg_avg
    (fun a b : F => Agreement.propIndicator (B (planePoint x u v a b)))

omit [DecidableEq F] in
/-- **The plane density is the average of its column densities.**  Columns are the lines in
direction `u` through the points `x + b·v`. -/
theorem planeEventDensity_eq_avg_col {m : ℕ} (B : (Fin m → F) → Prop) (x u v : Fin m → F) :
    planeEventDensity B x u v = Probability.avg (fun b : F => lineEventDensity B (x + b • v) u) := by
  rw [planeEventDensity, ← Probability.avg_equiv (Equiv.prodComm F F)]
  refine (Probability.avg_prod_eq_avg_avg
    (fun b a : F => Agreement.propIndicator (B (planePoint x u v a b)))).trans ?_
  refine Probability.avg_eq_of_const fun b => ?_
  refine Probability.avg_eq_of_const fun a => ?_
  rw [planePoint_eq_linePoint_col]

/-! ### (b') The Sampling Lemma on lines, in `linePoint` form

This is Lemma 4.3 (`PCP.BSVW03.sampling_lemma`) with the density re-phrased through
`linePoint`; it is the form the plane argument uses. -/

/-- **BSVW Lemma 4.3 in `linePoint` form.**  For a `λ`-biased direction family, a random line
`ℓ_{x, direction y}` has `B`-density within `ε` of `B`'s global density, except with probability
at most `(1/|𝔽| + λ)·μ/ε²`. -/
theorem sampling_lemma_lineEventDensity {m : ℕ}
    (B : (Fin m → F) → Prop) (direction : Y → (Fin m → F)) {lambda : ℝ}
    (hbias : PCP.BGHSV04.finiteFieldSmallBias direction lambda) (hlambda : 0 ≤ lambda)
    {ε : ℝ} (hε : 0 < ε) :
    eventProb (fun s : Y × (Fin m → F) =>
        ε < |lineEventDensity B s.2 (direction s.1) - eventProb B|) ≤
      (1 / (Fintype.card F : ℝ) + lambda) * eventProb B / ε ^ (2 : ℕ) := by
  have hcongr : (fun s : Y × (Fin m → F) =>
      ε < |lineEventDensity B s.2 (direction s.1) - eventProb B|) =
      fun s : Y × (Fin m → F) =>
        ε < |PCP.BGHSV04.finiteFieldLineEventDensity (F := F) B direction s - eventProb B| := by
    funext s
    rw [lineEventDensity_eq_finiteFieldLineEventDensity]
  rw [hcongr]
  exact sampling_lemma B direction hbias hlambda hε

end Density

/-! ## (c) Lagrange assembly of a family of line polynomials into a bivariate polynomial

Polishchuk–Spielman takes two bivariate polynomials: `R` of bidegree `(d, |B|-1)` — degree `d`
along each *column* — and `C` of bidegree `(|A|-1, e)` — degree `e` along each *row*.  On the plane
these are exactly the assemblies of the two families of line polynomials supplied by the lines
oracle: one univariate polynomial per column (a line in direction `u`) and one per row (a line in
direction `v`).  Assembling them is Lagrange interpolation across the `|𝔽|` rows resp. columns. -/

section Interpolation

variable [DecidableEq F]

/-- A univariate polynomial, read as a bivariate polynomial in the `i`-th variable alone. -/
def embedVar (i : Fin 2) (p : Polynomial F) : MvPolynomial (Fin 2) F :=
  Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X i) p

omit [Fintype F] [DecidableEq F] in
theorem embedVar_eq_sum (i : Fin 2) (p : Polynomial F) :
    embedVar i p = ∑ n ∈ Finset.range (p.natDegree + 1),
      MvPolynomial.C (p.coeff n) * (MvPolynomial.X i : MvPolynomial (Fin 2) F) ^ n :=
  Polynomial.eval₂_eq_sum_range _ _

omit [Fintype F] [DecidableEq F] in
/-- Evaluating an embedded univariate polynomial evaluates it at the corresponding coordinate. -/
@[simp] theorem eval_embedVar (i : Fin 2) (p : Polynomial F) (x : Fin 2 → F) :
    MvPolynomial.eval x (embedVar i p) = p.eval (x i) := by
  rw [embedVar, Polynomial.hom_eval₂]
  simp only [MvPolynomial.eval_X]
  rw [show ((MvPolynomial.eval x).comp (MvPolynomial.C : F →+* MvPolynomial (Fin 2) F)) =
      RingHom.id F from by ext a; simp]
  rw [Polynomial.eval₂_id]

omit [Fintype F] [DecidableEq F] in
/-- The embedded polynomial has degree at most `p.natDegree` in its own variable. -/
theorem degreeOf_embedVar_self_le (i : Fin 2) (p : Polynomial F) :
    MvPolynomial.degreeOf i (embedVar i p) ≤ p.natDegree := by
  rw [embedVar_eq_sum]
  refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun n hn => ?_)
  refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
  have hpow : MvPolynomial.degreeOf i
      ((MvPolynomial.X i : MvPolynomial (Fin 2) F) ^ n) ≤ n := by
    simp
  simp only [MvPolynomial.degreeOf_C, zero_add]
  exact hpow.trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))

omit [Fintype F] [DecidableEq F] in
/-- The embedded polynomial does not involve the other variable. -/
theorem degreeOf_embedVar_of_ne {i j : Fin 2} (hij : j ≠ i) (p : Polynomial F) :
    MvPolynomial.degreeOf j (embedVar i p) = 0 := by
  rw [embedVar_eq_sum]
  refine Nat.le_zero.mp ((MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun n _ => ?_))
  refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
  have hX : MvPolynomial.degreeOf j (MvPolynomial.X i : MvPolynomial (Fin 2) F) = 0 := by
    rw [MvPolynomial.degreeOf_X]
    simp [hij]
  have hpow : MvPolynomial.degreeOf j
      ((MvPolynomial.X i : MvPolynomial (Fin 2) F) ^ n) = 0 := by
    have := MvPolynomial.degreeOf_pow_le j (MvPolynomial.X i : MvPolynomial (Fin 2) F) n
    rw [hX] at this
    omega
  simp [hpow]

/-! ### The two assemblies

`Lagrange.basis Finset.univ id a` is the univariate indicator polynomial of the node `a ∈ 𝔽`; it
has degree `|𝔽| - 1`. -/

omit [Field F] [Fintype F] [DecidableEq F] in
theorem lagrange_injOn (s : Finset F) : Set.InjOn (id : F → F) (s : Set F) :=
  fun _ _ _ _ h => h

/-- The Lagrange indicator polynomial of the node `a ∈ 𝔽`, evaluated at a node. -/
theorem eval_lagrangeBasis (a α : F) :
    (Lagrange.basis (Finset.univ : Finset F) id a).eval α = if a = α then 1 else 0 := by
  by_cases h : a = α
  · subst h
    simpa using Lagrange.eval_basis_self (lagrange_injOn Finset.univ) (Finset.mem_univ a)
  · simpa [h] using Lagrange.eval_basis_of_ne (v := (id : F → F))
      (s := (Finset.univ : Finset F)) h (Finset.mem_univ α)

theorem natDegree_lagrangeBasis (a : F) :
    (Lagrange.basis (Finset.univ : Finset F) id a).natDegree = Fintype.card F - 1 := by
  simpa using Lagrange.natDegree_basis (lagrange_injOn Finset.univ) (Finset.mem_univ a)

/-- **Row assembly.**  Given one univariate polynomial `p a` per row `a ∈ 𝔽` (a line in the
second plane coordinate), `rowAssembly p` is the bivariate polynomial whose `a`-th row is `p a`.
It has degree `≤ |𝔽| - 1` in the first variable and `≤ max_a deg (p a)` in the second — the
bidegree Polishchuk–Spielman requires of its column-degree-bounded input `C`. -/
def rowAssembly (p : F → Polynomial F) : MvPolynomial (Fin 2) F :=
  ∑ a : F, embedVar 0 (Lagrange.basis (Finset.univ : Finset F) id a) * embedVar 1 (p a)

/-- **Column assembly.**  Given one univariate polynomial `q b` per column `b ∈ 𝔽` (a line in the
first plane coordinate), `colAssembly q` is the bivariate polynomial whose `b`-th column is `q b`.
It has degree `≤ max_b deg (q b)` in the first variable and `≤ |𝔽| - 1` in the second — the
bidegree Polishchuk–Spielman requires of its row-degree-bounded input `R`. -/
def colAssembly (q : F → Polynomial F) : MvPolynomial (Fin 2) F :=
  ∑ b : F, embedVar 0 (q b) * embedVar 1 (Lagrange.basis (Finset.univ : Finset F) id b)

@[simp] theorem eval_rowAssembly (p : F → Polynomial F) (α β : F) :
    MvPolynomial.eval ![α, β] (rowAssembly p) = (p α).eval β := by
  rw [rowAssembly, map_sum]
  rw [Finset.sum_eq_single α]
  · simp [eval_lagrangeBasis]
  · intro a _ ha
    simp [eval_lagrangeBasis, ha]
  · intro h
    exact absurd (Finset.mem_univ α) h

@[simp] theorem eval_colAssembly (q : F → Polynomial F) (α β : F) :
    MvPolynomial.eval ![α, β] (colAssembly q) = (q β).eval α := by
  rw [colAssembly, map_sum]
  rw [Finset.sum_eq_single β]
  · simp [eval_lagrangeBasis]
  · intro b _ hb
    simp [eval_lagrangeBasis, hb]
  · intro h
    exact absurd (Finset.mem_univ β) h

theorem degreeOf_rowAssembly_fst_le (p : F → Polynomial F) :
    MvPolynomial.degreeOf 0 (rowAssembly p) ≤ Fintype.card F - 1 := by
  refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun a _ => ?_)
  refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
  rw [degreeOf_embedVar_of_ne (by decide) (p a), add_zero]
  simpa [natDegree_lagrangeBasis] using
    degreeOf_embedVar_self_le 0 (Lagrange.basis (Finset.univ : Finset F) id a)

theorem degreeOf_rowAssembly_snd_le {d : ℕ} {p : F → Polynomial F}
    (hp : ∀ a, (p a).natDegree ≤ d) :
    MvPolynomial.degreeOf 1 (rowAssembly p) ≤ d := by
  refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun a _ => ?_)
  refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
  rw [degreeOf_embedVar_of_ne (by decide)
    (Lagrange.basis (Finset.univ : Finset F) id a), zero_add]
  exact (degreeOf_embedVar_self_le 1 (p a)).trans (hp a)

theorem degreeOf_colAssembly_fst_le {d : ℕ} {q : F → Polynomial F}
    (hq : ∀ b, (q b).natDegree ≤ d) :
    MvPolynomial.degreeOf 0 (colAssembly q) ≤ d := by
  refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun b _ => ?_)
  refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
  rw [degreeOf_embedVar_of_ne (by decide)
    (Lagrange.basis (Finset.univ : Finset F) id b), add_zero]
  exact (degreeOf_embedVar_self_le 0 (q b)).trans (hq b)

theorem degreeOf_colAssembly_snd_le (q : F → Polynomial F) :
    MvPolynomial.degreeOf 1 (colAssembly q) ≤ Fintype.card F - 1 := by
  refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun b _ => ?_)
  refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
  rw [degreeOf_embedVar_of_ne (by decide) (q b), zero_add]
  simpa [natDegree_lagrangeBasis] using
    degreeOf_embedVar_self_le 1 (Lagrange.basis (Finset.univ : Finset F) id b)

end Interpolation

/-! ## (c') The row and column polynomial families of a plane

Rows and columns of the plane are lines of the system, so the lines oracle `g` supplies a
univariate polynomial for each of them.  What `LineSystem` guarantees is only that the canonical
parametrization is affine and injective; the following lemmas turn that into the statement that
the readback along a *plane row (column) coordinate* is again a polynomial of the same degree. -/

section RowsAndColumns

variable {m : ℕ} {Y : Type*} {direction : Y → (Fin m → F)}

omit [Fintype F] in
/-- The direction of a canonical parametrization is nonzero: a constant `point` would contradict
`param_point`. -/
theorem LineSystem.affine_dir_ne_zero (L : LineSystem direction) (ℓ : L.Line)
    {b v : Fin m → F} (h : ∀ t : F, L.point ℓ t = b + t • v) : v ≠ 0 := by
  intro hv
  have h0 : L.point ℓ (0 : F) = b := by rw [h 0, hv]; simp
  have h1 : L.point ℓ (1 : F) = b := by rw [h 1, hv]; simp
  have heq : L.param ℓ (L.point ℓ (0 : F)) = L.param ℓ (L.point ℓ (1 : F)) := by rw [h0, h1]
  rw [L.param_point, L.param_point] at heq
  exact zero_ne_one heq

omit [Fintype F] in
/-- **The canonical parameter is an affine function of any affine coordinate on the line.**

If every point `w + t·v` lies on `ℓ`, then `t ↦ param ℓ (w + t·v)` is affine in `t`.  This is the
step that lets a plane row/column coordinate be used in place of the line's own parameter. -/
theorem exists_param_affine (L : LineSystem direction) (ℓ : L.Line) (w v : Fin m → F)
    (hmem : ∀ t : F, ∃ s : F, L.point ℓ s = w + t • v) :
    ∃ c₀ c₁ : F, ∀ t : F, L.param ℓ (w + t • v) = c₀ + t * c₁ := by
  classical
  obtain ⟨b, dir, hpt⟩ := L.point_affine ℓ
  have hdir : dir ≠ 0 := L.affine_dir_ne_zero ℓ hpt
  set s : F → F := fun t => Classical.choose (hmem t) with hsdef
  have hs : ∀ t, L.point ℓ (s t) = w + t • v := fun t => Classical.choose_spec (hmem t)
  have hparam : ∀ t, L.param ℓ (w + t • v) = s t := by
    intro t
    rw [← hs t, L.param_point]
  have key : ∀ t : F, b + (s t) • dir = w + t • v := by
    intro t
    rw [← hpt (s t), hs t]
  have h0 : b + (s 0) • dir = w := by simpa using key 0
  have h1 : v = (s 1 - s 0) • dir := by
    have := key 1
    rw [one_smul] at this
    rw [sub_smul]
    rw [← h0] at this
    -- `b + s 1 • dir = b + s 0 • dir + v`
    have hcancel : (s 1) • dir = (s 0) • dir + v := by
      have := this
      rw [add_assoc] at this
      exact (add_right_injective b this)
    rw [hcancel]
    abel
  refine ⟨s 0, s 1 - s 0, fun t => ?_⟩
  rw [hparam]
  have ht : (s t) • dir = (s 0 + t * (s 1 - s 0)) • dir := by
    have hk := key t
    rw [h1, smul_smul, ← h0] at hk
    have hk' : b + (s t) • dir = b + ((s 0) • dir + (t * (s 1 - s 0)) • dir) := by
      rw [hk]; abel
    have hcancel : (s t) • dir = (s 0) • dir + (t * (s 1 - s 0)) • dir :=
      add_right_injective b hk'
    rw [hcancel, ← add_smul]
  have := sub_eq_zero.mpr ht
  rw [← sub_smul, smul_eq_zero] at this
  rcases this with h | h
  · exact sub_eq_zero.mp h
  · exact absurd h hdir

omit [Fintype F] in
/-- **The readback along a plane row/column coordinate is a polynomial of the same degree.** -/
theorem exists_linePoly (L : LineSystem direction) (g : L.Line → Polynomial F) {d : ℕ}
    (ℓ : L.Line) (hdeg : (g ℓ).natDegree ≤ d) (w v : Fin m → F)
    (hmem : ∀ t : F, ∃ s : F, L.point ℓ s = w + t • v) :
    ∃ p : Polynomial F, p.natDegree ≤ d ∧
      ∀ t : F, p.eval t = lineReadback L g ℓ (w + t • v) := by
  obtain ⟨c₀, c₁, hc⟩ := exists_param_affine L ℓ w v hmem
  refine ⟨(g ℓ).comp (Polynomial.C c₀ + Polynomial.C c₁ * Polynomial.X), ?_, ?_⟩
  · refine Polynomial.natDegree_comp_le.trans ?_
    have hq : (Polynomial.C c₀ + Polynomial.C c₁ * Polynomial.X : Polynomial F).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans ?_
      have h1 : (Polynomial.C c₁ * Polynomial.X : Polynomial F).natDegree ≤ 1 := by
        simpa using Polynomial.natDegree_C_mul_le c₁ (Polynomial.X : Polynomial F)
      simp [h1]
    calc (g ℓ).natDegree * (Polynomial.C c₀ + Polynomial.C c₁ * Polynomial.X).natDegree
        ≤ d * 1 := Nat.mul_le_mul hdeg hq
      _ = d := by ring
  · intro t
    rw [Polynomial.eval_comp]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rw [lineReadback, hc t, mul_comm]

omit [Fintype F] in
/-- Every point of `ℓ_{x,y}` is a point of the canonical line `through x y`, in the form
`exists_linePoly` takes as hypothesis. -/
theorem point_through_mem (L : LineSystem direction) (x : Fin m → F) (y : Y) (t : F) :
    ∃ s : F, L.point (L.through x y) s = x + t • direction y :=
  L.point_through x y t

omit [Fintype F] in
/-- The line polynomial of the canonical line `ℓ_{x,y}`, in the coordinate `t ↦ x + t·y`. -/
theorem exists_linePoly_through (L : LineSystem direction) (g : L.Line → Polynomial F) {d : ℕ}
    (hdeg : ∀ ℓ, (g ℓ).natDegree ≤ d) (x : Fin m → F) (y : Y) :
    ∃ p : Polynomial F, p.natDegree ≤ d ∧
      ∀ t : F, p.eval t = lineReadback L g (L.through x y) (linePoint x (direction y) t) :=
  exists_linePoly L g (L.through x y) (hdeg _) x (direction y) (point_through_mem L x y)

end RowsAndColumns

/-! ## (c'') The two bivariate assemblies attached to a plane

`planeColReadback` and `planeRowReadback` are the values the lines oracle assigns to a plane point
through its column line (direction `u`, base `x + b·v`) resp. its row line (direction `v`, base
`x + a·u`).  Lemma 4.4's item 3 is the statement that these two agree at the origin `(0,0)`. -/

section PlaneAssembly

variable [DecidableEq F] {m : ℕ} {Y : Type*} {direction : Y → (Fin m → F)}

/-- The oracle's value at the plane point `(a,b)`, read off the *column* line — the line in
direction `direction y` through `x + b·(direction z)`. -/
def planeColReadback (L : LineSystem direction) (g : L.Line → Polynomial F)
    (x : Fin m → F) (y z : Y) (a b : F) : F :=
  lineReadback L g (L.through (x + b • direction z) y)
    (planePoint x (direction y) (direction z) a b)

/-- The oracle's value at the plane point `(a,b)`, read off the *row* line — the line in direction
`direction z` through `x + a·(direction y)`. -/
def planeRowReadback (L : LineSystem direction) (g : L.Line → Polynomial F)
    (x : Fin m → F) (y z : Y) (a b : F) : F :=
  lineReadback L g (L.through (x + a • direction y) z)
    (planePoint x (direction y) (direction z) a b)

omit [Fintype F] [DecidableEq F] in
/-- At the plane origin the column readback is the readback of `ℓ_{x,y}` at `x`. -/
@[simp] theorem planeColReadback_origin (L : LineSystem direction) (g : L.Line → Polynomial F)
    (x : Fin m → F) (y z : Y) :
    planeColReadback L g x y z 0 0 = lineReadback L g (L.through x y) x := by
  simp [planeColReadback]

omit [Fintype F] [DecidableEq F] in
/-- At the plane origin the row readback is the readback of `ℓ_{x,z}` at `x`. -/
@[simp] theorem planeRowReadback_origin (L : LineSystem direction) (g : L.Line → Polynomial F)
    (x : Fin m → F) (y z : Y) :
    planeRowReadback L g x y z 0 0 = lineReadback L g (L.through x z) x := by
  simp [planeRowReadback]

/-- **Row assembly on a plane.**  The family of row line polynomials assembles into a bivariate
polynomial of bidegree `(|𝔽|-1, d)` — the shape Polishchuk–Spielman requires of `C`. -/
theorem exists_planeRowAssembly (L : LineSystem direction) (g : L.Line → Polynomial F) {d : ℕ}
    (hdeg : ∀ ℓ, (g ℓ).natDegree ≤ d) (x : Fin m → F) (y z : Y) :
    ∃ C : MvPolynomial (Fin 2) F,
      MvPolynomial.degreeOf 0 C ≤ Fintype.card F - 1 ∧
      MvPolynomial.degreeOf 1 C ≤ d ∧
      ∀ a b : F, MvPolynomial.eval ![a, b] C = planeRowReadback L g x y z a b := by
  classical
  choose p hp hpe using
    fun a : F => exists_linePoly_through L g hdeg (x + a • direction y) z
  refine ⟨rowAssembly p, degreeOf_rowAssembly_fst_le p, degreeOf_rowAssembly_snd_le hp,
    fun a b => ?_⟩
  rw [eval_rowAssembly]
  exact hpe a b

/-- **Column assembly on a plane.**  The family of column line polynomials assembles into a
bivariate polynomial of bidegree `(d, |𝔽|-1)` — the shape Polishchuk–Spielman requires of `R`. -/
theorem exists_planeColAssembly (L : LineSystem direction) (g : L.Line → Polynomial F) {d : ℕ}
    (hdeg : ∀ ℓ, (g ℓ).natDegree ≤ d) (x : Fin m → F) (y z : Y) :
    ∃ R : MvPolynomial (Fin 2) F,
      MvPolynomial.degreeOf 0 R ≤ d ∧
      MvPolynomial.degreeOf 1 R ≤ Fintype.card F - 1 ∧
      ∀ a b : F, MvPolynomial.eval ![a, b] R = planeColReadback L g x y z a b := by
  classical
  choose q hq hqe using
    fun b : F => exists_linePoly_through L g hdeg (x + b • direction z) y
  refine ⟨colAssembly q, degreeOf_colAssembly_fst_le hq, degreeOf_colAssembly_snd_le q,
    fun a b => ?_⟩
  rw [eval_colAssembly, hqe b a, planeColReadback, planePoint_eq_linePoint_col]

end PlaneAssembly

/-! ## (d) The Polishchuk–Spielman application on a plane

`polishchukSpielman_bivariateTheorem` is instantiated at `A = B = (Finset.univ : Finset F)`; the
product carrier `↥univ × ↥univ` is the plane's coordinate space `𝔽 × 𝔽` via `planeCoordEquiv`. -/

section PSApplication

variable [DecidableEq F]

omit [DecidableEq F] in
/-- **The degree threshold Polishchuk–Spielman needs, from `5·d ≤ |𝔽|`.**

`2·(d/|A| + e/|B| + γ) < 1` at `A = B = univ`, `e = d` reads `4d/|𝔽| + 2γ < 1`; with
`d ≤ |𝔽|/5` and `γ < 1/10` this holds.  The paper's `3·d ≤ |𝔽|` does **not** suffice for this
packaged form; BSVW do not optimize constants. -/
theorem psThreshold_of_five_mul_le {d : ℕ} (hd : 5 * d ≤ Fintype.card F)
    {γ : ℝ} (hγlt : γ < 1 / 10) :
    2 * ((d : ℝ) / (((Finset.univ : Finset F)).card : ℝ) +
      (d : ℝ) / (((Finset.univ : Finset F)).card : ℝ) + γ) < 1 := by
  have hcard : ((Finset.univ : Finset F)).card = Fintype.card F := Finset.card_univ
  have hpos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  have hdle : (5 : ℝ) * (d : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hd
  have hratio : (d : ℝ) / (Fintype.card F : ℝ) ≤ 1 / 5 := by
    rw [div_le_div_iff₀ hpos (by norm_num : (0:ℝ) < 5)]
    linarith
  rw [hcard]
  linarith

/-- **(d) The Polishchuk–Spielman step on a plane.**

If the column readbacks and the row readbacks disagree on fewer than a `γ²` fraction of the plane,
then there is a bidegree-`(d,d)` bivariate polynomial `Q` agreeing with both outside a `2γ²`
fraction of the plane.  This is `PCP.BenSassonSudan.polishchukSpielman_bivariateTheorem` instantiated at
`A = B = (Finset.univ : Finset F)`, whose product carrier is exactly the plane. -/
theorem exists_planeCommonPolynomial {m : ℕ} {Y : Type*} {direction : Y → (Fin m → F)}
    (L : LineSystem direction) (g : L.Line → Polynomial F) {d : ℕ}
    (hdeg : ∀ ℓ, (g ℓ).natDegree ≤ d) (x : Fin m → F) (y z : Y)
    (hd : 5 * d ≤ Fintype.card F) {γ : ℝ} (hγ : 0 < γ) (hγlt : γ < 1 / 10)
    (hdis : eventProb (fun p : F × F =>
      planeColReadback L g x y z p.1 p.2 ≠ planeRowReadback L g x y z p.1 p.2) < γ ^ 2) :
    ∃ Q : MvPolynomial (Fin 2) F,
      MvPolynomial.degreeOf 0 Q ≤ d ∧ MvPolynomial.degreeOf 1 Q ≤ d ∧
      eventProb (fun p : F × F =>
        planeColReadback L g x y z p.1 p.2 ≠ MvPolynomial.eval ![p.1, p.2] Q ∨
          planeRowReadback L g x y z p.1 p.2 ≠ MvPolynomial.eval ![p.1, p.2] Q) <
        2 * γ ^ 2 := by
  classical
  obtain ⟨R, hR₀, _, hRe⟩ := exists_planeColAssembly L g hdeg x y z
  obtain ⟨C, _, hC₁, hCe⟩ := exists_planeRowAssembly L g hdeg x y z
  have hdis' : Probability.eventProb (fun p :
      {a : F // a ∈ (Finset.univ : Finset F)} × {b : F // b ∈ (Finset.univ : Finset F)} =>
      PCP.BenSassonSudan.psBivariateEval (Finset.univ : Finset F) Finset.univ R p ≠
        PCP.BenSassonSudan.psBivariateEval (Finset.univ : Finset F) Finset.univ C p) < γ ^ 2 := by
    rw [eventProb_equiv (planeCoordEquiv F) _
      (fun p : F × F =>
        planeColReadback L g x y z p.1 p.2 ≠ planeRowReadback L g x y z p.1 p.2)
      (fun p => by simp [PCP.BenSassonSudan.psBivariateEval, hRe, hCe])]
    exact hdis
  obtain ⟨Q, hQ₀, hQ₁, hQ⟩ := PCP.BenSassonSudan.polishchukSpielman_bivariateTheorem
    (Finset.univ : Finset F) Finset.univ Finset.univ_nonempty Finset.univ_nonempty d d γ R C
    hR₀ hC₁ hγ hdis'
    (psThreshold_of_five_mul_le hd hγlt)
  refine ⟨Q, hQ₀, hQ₁, ?_⟩
  have htrans : Probability.eventProb (fun p :
      {a : F // a ∈ (Finset.univ : Finset F)} × {b : F // b ∈ (Finset.univ : Finset F)} =>
      PCP.BenSassonSudan.psBivariateEval (Finset.univ : Finset F) Finset.univ R p ≠
          PCP.BenSassonSudan.psBivariateEval (Finset.univ : Finset F) Finset.univ Q p ∨
        PCP.BenSassonSudan.psBivariateEval (Finset.univ : Finset F) Finset.univ C p ≠
          PCP.BenSassonSudan.psBivariateEval (Finset.univ : Finset F) Finset.univ Q p) =
      eventProb (fun p : F × F =>
        planeColReadback L g x y z p.1 p.2 ≠ MvPolynomial.eval ![p.1, p.2] Q ∨
          planeRowReadback L g x y z p.1 p.2 ≠ MvPolynomial.eval ![p.1, p.2] Q) :=
    eventProb_equiv (planeCoordEquiv F) _ _
      (fun p => by simp [PCP.BenSassonSudan.psBivariateEval, hRe, hCe])
  rw [← htrans]
  exact hQ

end PSApplication

/-! ## (e) From the common bivariate polynomial back to the origin

The last step of the sketch: a bidegree-`(d,d)` polynomial `Q` that agrees with the column
readbacks on more than `d` points of the plane's column `b = 0`, and with the row readbacks on more
than `d` points of the plane's row `a = 0`, forces the two line polynomials through the origin to
take the same value there.  The mechanism is univariate rigidity: two degree-`≤ d` polynomials
agreeing at more than `d` points coincide. -/

section Slices

variable [DecidableEq F]

/-- `Q` with its second variable frozen at `β`, as a univariate polynomial in the first. -/
def sliceFst (Q : MvPolynomial (Fin 2) F) (β : F) : Polynomial F :=
  MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, Polynomial.C β] Q

/-- `Q` with its first variable frozen at `α`, as a univariate polynomial in the second. -/
def sliceSnd (Q : MvPolynomial (Fin 2) F) (α : F) : Polynomial F :=
  MvPolynomial.eval₂ Polynomial.C ![Polynomial.C α, Polynomial.X] Q

omit [Fintype F] [DecidableEq F] in
@[simp] theorem eval_sliceFst (Q : MvPolynomial (Fin 2) F) (β α : F) :
    (sliceFst Q β).eval α = MvPolynomial.eval ![α, β] Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [sliceFst]
  | add p q hp hq =>
      have h : sliceFst (p + q) β = sliceFst p β + sliceFst q β := by
        simp [sliceFst, MvPolynomial.eval₂_add]
      rw [h, Polynomial.eval_add, hp, hq, map_add]
  | mul_X p i hp =>
      have h : sliceFst (p * MvPolynomial.X i) β
          = sliceFst p β * (![Polynomial.X, Polynomial.C β] i) := by
        simp [sliceFst, MvPolynomial.eval₂_mul]
      rw [h, Polynomial.eval_mul, hp, map_mul, MvPolynomial.eval_X]
      congr 1
      fin_cases i <;> simp

omit [Fintype F] [DecidableEq F] in
@[simp] theorem eval_sliceSnd (Q : MvPolynomial (Fin 2) F) (α β : F) :
    (sliceSnd Q α).eval β = MvPolynomial.eval ![α, β] Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [sliceSnd]
  | add p q hp hq =>
      have h : sliceSnd (p + q) α = sliceSnd p α + sliceSnd q α := by
        simp [sliceSnd, MvPolynomial.eval₂_add]
      rw [h, Polynomial.eval_add, hp, hq, map_add]
  | mul_X p i hp =>
      have h : sliceSnd (p * MvPolynomial.X i) α
          = sliceSnd p α * (![Polynomial.C α, Polynomial.X] i) := by
        simp [sliceSnd, MvPolynomial.eval₂_mul]
      rw [h, Polynomial.eval_mul, hp, map_mul, MvPolynomial.eval_X]
      congr 1
      fin_cases i <;> simp

omit [Fintype F] [DecidableEq F] in
theorem natDegree_sliceFst_le (Q : MvPolynomial (Fin 2) F) (β : F) :
    (sliceFst Q β).natDegree ≤ MvPolynomial.degreeOf 0 Q := by
  classical
  rw [sliceFst, MvPolynomial.eval₂_eq']
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun dd hdd => ?_
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  refine (Polynomial.natDegree_mul_le).trans ?_
  have h0 : ((Polynomial.X : Polynomial F) ^ dd 0).natDegree ≤ dd 0 := by
    simp
  have h1 : ((Polynomial.C β : Polynomial F) ^ dd 1).natDegree = 0 := by
    simp [Polynomial.natDegree_pow]
  have := MvPolynomial.monomial_le_degreeOf (0 : Fin 2) hdd
  omega

omit [Fintype F] [DecidableEq F] in
theorem natDegree_sliceSnd_le (Q : MvPolynomial (Fin 2) F) (α : F) :
    (sliceSnd Q α).natDegree ≤ MvPolynomial.degreeOf 1 Q := by
  classical
  rw [sliceSnd, MvPolynomial.eval₂_eq']
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun dd hdd => ?_
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  refine (Polynomial.natDegree_mul_le).trans ?_
  have h0 : ((Polynomial.C α : Polynomial F) ^ dd 0).natDegree = 0 := by
    simp [Polynomial.natDegree_pow]
  have h1 : ((Polynomial.X : Polynomial F) ^ dd 1).natDegree ≤ dd 1 := by
    simp
  have := MvPolynomial.monomial_le_degreeOf (1 : Fin 2) hdd
  omega

omit [Fintype F] [DecidableEq F] in
/-- **Univariate rigidity.**  Two polynomials of degree at most `d` agreeing at more than `d`
points of the field are equal. -/
theorem polynomial_eq_of_natDegree_le_of_card_lt {d : ℕ} {p q : Polynomial F}
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) {S : Finset F} (hcard : d < S.card)
    (heval : ∀ t ∈ S, p.eval t = q.eval t) : p = q := by
  refine Polynomial.eq_of_degrees_lt_of_eval_finset_eq S ?_ ?_ heval
  · exact lt_of_le_of_lt Polynomial.degree_le_natDegree
      (by exact_mod_cast Nat.lt_of_le_of_lt hp hcard)
  · exact lt_of_le_of_lt Polynomial.degree_le_natDegree
      (by exact_mod_cast Nat.lt_of_le_of_lt hq hcard)

omit [Fintype F] [DecidableEq F] in
/-- **Slice rigidity.**  A univariate polynomial of degree `≤ d` agreeing with the `β`-slice of a
bivariate polynomial of first-variable degree `≤ d` at more than `d` points agrees with it
everywhere. -/
theorem eval_eq_of_slice_agree_fst {d : ℕ} {Q : MvPolynomial (Fin 2) F} {p : Polynomial F}
    (hQ : MvPolynomial.degreeOf 0 Q ≤ d) (hp : p.natDegree ≤ d) {β : F} {S : Finset F}
    (hcard : d < S.card) (heval : ∀ a ∈ S, p.eval a = MvPolynomial.eval ![a, β] Q) (α : F) :
    p.eval α = MvPolynomial.eval ![α, β] Q := by
  have hEq : p = sliceFst Q β :=
    polynomial_eq_of_natDegree_le_of_card_lt hp
      ((natDegree_sliceFst_le Q β).trans hQ) hcard (fun t ht => by
        rw [eval_sliceFst]; exact heval t ht)
  rw [hEq, eval_sliceFst]

omit [Fintype F] [DecidableEq F] in
/-- The column analogue of `eval_eq_of_slice_agree_fst`. -/
theorem eval_eq_of_slice_agree_snd {d : ℕ} {Q : MvPolynomial (Fin 2) F} {p : Polynomial F}
    (hQ : MvPolynomial.degreeOf 1 Q ≤ d) (hp : p.natDegree ≤ d) {α : F} {S : Finset F}
    (hcard : d < S.card) (heval : ∀ b ∈ S, p.eval b = MvPolynomial.eval ![α, b] Q) (β : F) :
    p.eval β = MvPolynomial.eval ![α, β] Q := by
  have hEq : p = sliceSnd Q α :=
    polynomial_eq_of_natDegree_le_of_card_lt hp
      ((natDegree_sliceSnd_le Q α).trans hQ) hcard (fun t ht => by
        rw [eval_sliceSnd]; exact heval t ht)
  rw [hEq, eval_sliceSnd]

end Slices

/-! ## GLRSW Claim A.10 — the four Sampling-Lemma events

BSVW03 only sketches Lemma 4.4.  The detailed argument is Appendix A.3 of

> Guruswami, Lin, Ren, Sun, Wu, *Almost Optimal Time Lower Bound for Approximating Parameterized
> Clique, CSP, and More, under ETH*, ECCC TR24-075 rev. 1,

whose Lemma A.8 is BSVW's Lemma 4.4 (their `γ` is BSVW's `δ'`, their `δ/γ` is BSVW's `γ`).  Their
statement is *parallel* (`f : 𝔽^m → 𝔽^t`); everything below is the `t = 1` specialization, which
is exactly BSVW's setting and drops all component indexing.

GLRSW's Claim A.10 collects four events, each holding with probability
`1 - 2³⁰·γ·(1/|𝔽| + λ)`:

* (a), (b): `f` agrees with the line polynomials at most points of the two lines `ℓ_{x,y₁}`,
  `ℓ_{x,y₂}`;
* (c), (d): the same at most points of the plane spanned by them. -/

section ClaimA10

variable [DecidableEq F] {m : ℕ} {Y : Type*} [Fintype Y] [Nonempty Y]
  {direction : Y → (Fin m → F)}

/-- GLRSW's `B_y` (proof of Claim A.10): the points at which `f` disagrees with the polynomial
the oracle assigns to the line through that point in direction `y`. -/
def lineBadSet (L : LineSystem direction) (g : L.Line → Polynomial F) (f : (Fin m → F) → F)
    (y : Y) : (Fin m → F) → Prop :=
  fun w => lineReadback L g (L.through w y) w ≠ f w

/-- **GLRSW Claim A.10 items (a) and (b)**, for a *fixed* second direction `y₂`.

If the bad set `B_{y₂}` has density at most `γ ≤ 1/400`, then the probability over a random line
`ℓ_{x,y₁}` that `B_{y₂}` occupies more than a `1/200` fraction of it is at most
`160000·(1/|𝔽| + λ)·γ`.  Item (b) is the same statement with the roles of the two directions
exchanged, so this single lemma covers both. -/
theorem claimA10_line_failure_le
    (L : LineSystem direction) (g : L.Line → Polynomial F) (f : (Fin m → F) → F) (y₂ : Y)
    {lambda γ : ℝ} (hbias : PCP.BGHSV04.finiteFieldSmallBias direction lambda) (hlambda : 0 ≤ lambda)
    (hB : eventProb (lineBadSet L g f y₂) ≤ γ) (hγ : γ ≤ 1 / 400) :
    eventProb (fun s : Y × (Fin m → F) =>
        ¬ lineEventDensity (lineBadSet L g f y₂) s.2 (direction s.1) ≤ 1 / 200) ≤
      160000 * (1 / (Fintype.card F : ℝ) + lambda) * γ := by
  classical
  set B := lineBadSet L g f y₂ with hBdef
  have hBnn : 0 ≤ eventProb B := eventProb_nonneg B
  have hcard : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  have hfac : 0 ≤ 1 / (Fintype.card F : ℝ) + lambda := by positivity
  have hmono : eventProb (fun s : Y × (Fin m → F) =>
      ¬ lineEventDensity B s.2 (direction s.1) ≤ 1 / 200) ≤
      eventProb (fun s : Y × (Fin m → F) =>
        (1 / 400 : ℝ) < |lineEventDensity B s.2 (direction s.1) - eventProb B|) := by
    refine eventProb_mono fun s hs => ?_
    have hs' : (1 / 200 : ℝ) < lineEventDensity B s.2 (direction s.1) := lt_of_not_ge hs
    refine lt_of_lt_of_le ?_ (le_abs_self _)
    linarith
  have hsamp := sampling_lemma_lineEventDensity B direction hbias hlambda
    (by norm_num : (0 : ℝ) < 1 / 400)
  refine hmono.trans (hsamp.trans ?_)
  have hrw : (1 / (Fintype.card F : ℝ) + lambda) * eventProb B / (1 / 400 : ℝ) ^ (2 : ℕ) =
      160000 * (1 / (Fintype.card F : ℝ) + lambda) * eventProb B := by
    field_simp
    ring
  rw [hrw]
  have := mul_le_mul_of_nonneg_left hB (by positivity : (0:ℝ) ≤ 160000 * (1 / (Fintype.card F : ℝ) + lambda))
  linarith

/-- The disagreement density of `f` with the oracle's polynomial for the line `ℓ_{w,y}`, along that
line.  This is the quantity thresholded in GLRSW's eq. (15). -/
def lineDisagreementDensity (L : LineSystem direction) (g : L.Line → Polynomial F)
    (f : (Fin m → F) → F) (w : Fin m → F) (y : Y) : ℝ :=
  Probability.avg (fun j : F => Agreement.propIndicator
    (lineReadback L g (L.through w y) (linePoint w (direction y) j) ≠ f (linePoint w (direction y) j)))

/-- GLRSW's `B̄_y` (their eq. (15)): the points whose own `y`-line polynomial disagrees with `f` on
more than a `2⁻¹⁰` fraction of that line. -/
def planeBadSet (L : LineSystem direction) (g : L.Line → Polynomial F) (f : (Fin m → F) → F)
    (y : Y) : (Fin m → F) → Prop :=
  fun w => (1 : ℝ) / 1024 < lineDisagreementDensity L g f w y

/-- **The canonical line system really is canonical.**

BSVW fix "some canonical parameterization of *each line*", so the representative of a line does
not depend on which of its points is used to name it: `ℓ_{x,y} = ℓ_{x + t·y, y}`.  This is a
property of the parametrization in exactly the same sense as `LineSystem.point_through`, and
GLRSW use it explicitly in the proof of Claim A.10 ("since `ℓ_{x,y₂} = ℓ_{x+j·y₂,y₂}`").

It is stated as a separate predicate on `LineSystem` (defined in the
module `PCP.BSVW03.LowDegree.Test`) rather than as a field of that structure. -/
def IsCanonicalLineSystem (L : LineSystem direction) : Prop :=
  ∀ (x : Fin m → F) (y : Y) (t : F), L.through (linePoint x (direction y) t) y = L.through x y

omit [DecidableEq F] [Fintype Y] [Nonempty Y] in
/-- With a canonical line system, the line-restricted disagreement density of `w` is the density
of `B_y` along the line `ℓ_{w,y}`: the oracle's polynomial is the same one at every point of the
line (GLRSW, proof of Claim A.10). -/
theorem lineDisagreementDensity_eq_avg_lineBadSet (L : LineSystem direction)
    (hL : IsCanonicalLineSystem L) (g : L.Line → Polynomial F) (f : (Fin m → F) → F)
    (w : Fin m → F) (y : Y) :
    lineDisagreementDensity L g f w y =
      Probability.avg (fun j : F =>
        Agreement.propIndicator (lineBadSet L g f y (linePoint w (direction y) j))) := by
  refine Probability.avg_eq_of_const fun j => ?_
  unfold lineBadSet
  rw [hL w y j]

omit [DecidableEq F] [Fintype Y] [Nonempty Y] in
/-- The average over the domain of the line-restricted disagreement density is the density of
`B_y` itself.  This is the identity behind GLRSW's eq. (16). -/
theorem avg_lineDisagreementDensity_eq (L : LineSystem direction)
    (hL : IsCanonicalLineSystem L) (g : L.Line → Polynomial F) (f : (Fin m → F) → F) (y : Y) :
    Probability.avg (fun w : Fin m → F => lineDisagreementDensity L g f w y) =
      eventProb (lineBadSet L g f y) := by
  classical
  set B := lineBadSet L g f y with hBdef
  set v := direction y with hvdef
  have h1 : (fun w : Fin m → F => lineDisagreementDensity L g f w y) =
      fun w : Fin m → F =>
        Probability.avg (fun j : F => Agreement.propIndicator (B (linePoint w v j))) :=
    funext fun w => lineDisagreementDensity_eq_avg_lineBadSet L hL g f w y
  rw [h1]
  have hfub : Probability.avg (fun w : Fin m → F =>
        Probability.avg (fun j : F => Agreement.propIndicator (B (linePoint w v j)))) =
      Probability.avg (fun j : F =>
        Probability.avg (fun w : Fin m → F => Agreement.propIndicator (B (linePoint w v j)))) := by
    rw [← Probability.avg_prod_eq_avg_avg
      (fun (w : Fin m → F) (j : F) => Agreement.propIndicator (B (linePoint w v j)))]
    rw [← Probability.avg_prod_eq_avg_avg
      (fun (j : F) (w : Fin m → F) => Agreement.propIndicator (B (linePoint w v j)))]
    exact (Probability.avg_equiv (Equiv.prodComm F (Fin m → F))
      (fun p : (Fin m → F) × F => Agreement.propIndicator (B (linePoint p.1 v p.2)))).symm
  rw [hfub]
  have hinner : ∀ j : F,
      Probability.avg (fun w : Fin m → F => Agreement.propIndicator (B (linePoint w v j))) =
        eventProb B := by
    intro j
    have hshift : (fun w : Fin m → F => Agreement.propIndicator (B (linePoint w v j))) =
        fun w : Fin m → F =>
          (fun w' : Fin m → F => Agreement.propIndicator (B w')) (Equiv.addRight (j • v) w) := by
      funext w
      rfl
    rw [hshift,
      Probability.avg_equiv (Equiv.addRight (j • v))
        (fun w' : Fin m → F => Agreement.propIndicator (B w'))]
    unfold eventProb
    refine Probability.avg_eq_of_const fun w => ?_
    by_cases hb : B w <;> simp [Agreement.propIndicator, hb]
  rw [Probability.avg_eq_of_const hinner, Probability.avg_const]

omit [Fintype Y] [Nonempty Y] in
/-- **Markov for `B̄_y`** (GLRSW, eq. (16)):
`|B̄_y|/|𝔽^m| ≤ 2¹⁰·|B_y|/|𝔽^m|`. -/
theorem eventProb_planeBadSet_le (L : LineSystem direction) (hL : IsCanonicalLineSystem L)
    (g : L.Line → Polynomial F) (f : (Fin m → F) → F) (y : Y) :
    eventProb (planeBadSet L g f y) ≤ 1024 * eventProb (lineBadSet L g f y) := by
  classical
  have hnn : ∀ w : Fin m → F, 0 ≤ lineDisagreementDensity L g f w y := by
    intro w
    refine Probability.avg_nonneg fun j => ?_
    by_cases hb : lineReadback L g (L.through w y) (linePoint w (direction y) j) ≠
      f (linePoint w (direction y) j) <;> simp [Agreement.propIndicator, hb]
  have hmark := PCP.eventProb_mul_le_avg_of_event_imp_le
    (planeBadSet L g f y) (fun w : Fin m → F => lineDisagreementDensity L g f w y) hnn
    (fun w hw => le_of_lt hw)
  rw [avg_lineDisagreementDensity_eq L hL g f y] at hmark
  linarith

end ClaimA10

/-! ### Items (c) and (d): the plane events -/

section PlaneEvents

variable [DecidableEq F] {m : ℕ} {Y : Type*} [Fintype Y] [Nonempty Y]
  {direction : Y → (Fin m → F)}

/-- The fraction of the plane on which `f` disagrees with the *row* line polynomials — the
quantity thresholded in GLRSW Claim A.10 item (c). -/
def planeRowDisagreementDensity (L : LineSystem direction) (g : L.Line → Polynomial F)
    (f : (Fin m → F) → F) (x : Fin m → F) (y z : Y) : ℝ :=
  Probability.avg (fun p : F × F => Agreement.propIndicator
    (planeRowReadback L g x y z p.1 p.2 ≠ f (planePoint x (direction y) (direction z) p.1 p.2)))

/-- The fraction of the plane on which `f` disagrees with the *column* line polynomials — the
quantity thresholded in GLRSW Claim A.10 item (d). -/
def planeColDisagreementDensity (L : LineSystem direction) (g : L.Line → Polynomial F)
    (f : (Fin m → F) → F) (x : Fin m → F) (y z : Y) : ℝ :=
  Probability.avg (fun p : F × F => Agreement.propIndicator
    (planeColReadback L g x y z p.1 p.2 ≠ f (planePoint x (direction y) (direction z) p.1 p.2)))

omit [Fintype Y] [Nonempty Y] in
/-- A line-restricted disagreement density is a density: it lies in `[0,1]`. -/
theorem lineDisagreementDensity_le_one (L : LineSystem direction) (g : L.Line → Polynomial F)
    (f : (Fin m → F) → F) (w : Fin m → F) (y : Y) :
    lineDisagreementDensity L g f w y ≤ 1 := by
  classical
  rw [show (1 : ℝ) = Probability.avg (fun _ : F => (1 : ℝ)) from (Probability.avg_const 1).symm]
  refine Probability.avg_le_avg fun j => ?_
  by_cases hb : lineReadback L g (L.through w y) (linePoint w (direction y) j) ≠
    f (linePoint w (direction y) j) <;> simp [Agreement.propIndicator, hb]

omit [Fintype Y] [Nonempty Y] in
/-- The pointwise bound behind GLRSW's eq. (17): a row of the plane either sits outside `B̄`, and
then contributes at most `2⁻¹⁰`, or sits inside it and contributes at most `1`. -/
theorem lineDisagreementDensity_le_add_indicator (L : LineSystem direction)
    (g : L.Line → Polynomial F) (f : (Fin m → F) → F) (w : Fin m → F) (y : Y) :
    lineDisagreementDensity L g f w y ≤
      1 / 1024 + Agreement.propIndicator (planeBadSet L g f y w) := by
  classical
  by_cases hb : planeBadSet L g f y w
  · have h1 := lineDisagreementDensity_le_one L g f w y
    simp only [Agreement.propIndicator, hb, ite_true]
    linarith
  · have h1 : lineDisagreementDensity L g f w y ≤ 1 / 1024 := by
      unfold planeBadSet at hb
      exact le_of_not_gt hb
    simp only [Agreement.propIndicator, hb, ite_false]
    linarith

omit [Fintype Y] [Nonempty Y] in
/-- **Claim A.10 item (c)** (GLRSW, eq. (17)): if the line
`ℓ_{x,y}` meets `B̄_z` in at most a `1/300` fraction of its points, then `f` disagrees with the row
line polynomials on at most a `1/300 + 2⁻¹⁰ < 1/200` fraction of the plane. -/
theorem planeRowDisagreementDensity_le
    (L : LineSystem direction) (g : L.Line → Polynomial F) (f : (Fin m → F) → F)
    (x : Fin m → F) (y z : Y)
    (h : lineEventDensity (planeBadSet L g f z) x (direction y) ≤ 1 / 300) :
    planeRowDisagreementDensity L g f x y z ≤ 1 / 200 := by
  classical
  have hEq : planeRowDisagreementDensity L g f x y z =
      Probability.avg (fun i : F => lineDisagreementDensity L g f (x + i • direction y) z) := by
    unfold planeRowDisagreementDensity lineDisagreementDensity
    exact Probability.avg_prod_eq_avg_avg
      (fun (i j : F) => Agreement.propIndicator
        (planeRowReadback L g x y z i j ≠
          f (planePoint x (direction y) (direction z) i j)))
  have hle : Probability.avg (fun i : F => lineDisagreementDensity L g f (x + i • direction y) z) ≤
      Probability.avg (fun i : F => 1 / 1024 +
        Agreement.propIndicator (planeBadSet L g f z (x + i • direction y))) :=
    Probability.avg_le_avg fun i =>
      lineDisagreementDensity_le_add_indicator L g f (x + i • direction y) z
  rw [Probability.avg_const_add] at hle
  have hbad : Probability.avg (fun i : F =>
      Agreement.propIndicator (planeBadSet L g f z (x + i • direction y))) ≤ 1 / 300 := h
  rw [hEq]
  linarith

omit [Fintype Y] [Nonempty Y] in
/-- **Claim A.10 item (d)**, the column mirror image of `planeRowDisagreementDensity_le`. -/
theorem planeColDisagreementDensity_le
    (L : LineSystem direction) (g : L.Line → Polynomial F) (f : (Fin m → F) → F)
    (x : Fin m → F) (y z : Y)
    (h : lineEventDensity (planeBadSet L g f y) x (direction z) ≤ 1 / 300) :
    planeColDisagreementDensity L g f x y z ≤ 1 / 200 := by
  classical
  have hEq : planeColDisagreementDensity L g f x y z =
      Probability.avg (fun j : F => lineDisagreementDensity L g f (x + j • direction z) y) := by
    unfold planeColDisagreementDensity
    rw [← Probability.avg_equiv (Equiv.prodComm F F)]
    refine (Probability.avg_prod_eq_avg_avg
      (fun (j i : F) => Agreement.propIndicator
        (planeColReadback L g x y z i j ≠
          f (planePoint x (direction y) (direction z) i j)))).trans ?_
    refine Probability.avg_eq_of_const fun j => ?_
    refine Probability.avg_eq_of_const fun i => ?_
    rw [planeColReadback, planePoint_eq_linePoint_col]
  have hle : Probability.avg (fun j : F => lineDisagreementDensity L g f (x + j • direction z) y) ≤
      Probability.avg (fun j : F => 1 / 1024 +
        Agreement.propIndicator (planeBadSet L g f y (x + j • direction z))) :=
    Probability.avg_le_avg fun j =>
      lineDisagreementDensity_le_add_indicator L g f (x + j • direction z) y
  rw [Probability.avg_const_add] at hle
  have hbad : Probability.avg (fun j : F =>
      Agreement.propIndicator (planeBadSet L g f y (x + j • direction z))) ≤ 1 / 300 := h
  rw [hEq]
  linarith

omit [Fintype Y] [Nonempty Y] in
/-- **From Claim A.10 (c) and (d) to the row/column disagreement bound**
(GLRSW, eq. (14)): if `f` agrees with the row polynomials and with
the column polynomials on all but `1/200` of the plane each, then the row and column readbacks
disagree on at most `1/100` of the plane. -/
theorem eventProb_rowColDisagree_le
    (L : LineSystem direction) (g : L.Line → Polynomial F) (f : (Fin m → F) → F)
    (x : Fin m → F) (y z : Y)
    (hrow : planeRowDisagreementDensity L g f x y z ≤ 1 / 200)
    (hcol : planeColDisagreementDensity L g f x y z ≤ 1 / 200) :
    eventProb (fun p : F × F =>
      planeColReadback L g x y z p.1 p.2 ≠ planeRowReadback L g x y z p.1 p.2) ≤ 1 / 100 := by
  classical
  have hrowEq : planeRowDisagreementDensity L g f x y z =
      eventProb (fun p : F × F => planeRowReadback L g x y z p.1 p.2 ≠
        f (planePoint x (direction y) (direction z) p.1 p.2)) := by
    unfold planeRowDisagreementDensity eventProb
    refine Probability.avg_eq_of_const fun p => ?_
    by_cases h : planeRowReadback L g x y z p.1 p.2 =
        f (planePoint x (direction y) (direction z) p.1 p.2) <;>
      simp [Agreement.propIndicator, h]
  have hcolEq : planeColDisagreementDensity L g f x y z =
      eventProb (fun p : F × F => planeColReadback L g x y z p.1 p.2 ≠
        f (planePoint x (direction y) (direction z) p.1 p.2)) := by
    unfold planeColDisagreementDensity eventProb
    refine Probability.avg_eq_of_const fun p => ?_
    by_cases h : planeColReadback L g x y z p.1 p.2 =
        f (planePoint x (direction y) (direction z) p.1 p.2) <;>
      simp [Agreement.propIndicator, h]
  have hmono : eventProb (fun p : F × F =>
      planeColReadback L g x y z p.1 p.2 ≠ planeRowReadback L g x y z p.1 p.2) ≤
      eventProb (fun p : F × F =>
        planeColReadback L g x y z p.1 p.2 ≠
            f (planePoint x (direction y) (direction z) p.1 p.2) ∨
          planeRowReadback L g x y z p.1 p.2 ≠
            f (planePoint x (direction y) (direction z) p.1 p.2)) := by
    refine eventProb_mono fun p hp => ?_
    by_contra hcon
    push Not at hcon
    exact hp (by rw [hcon.1, hcon.2])
  have hor := Probability.eventProb_or_le
    (fun p : F × F => planeColReadback L g x y z p.1 p.2 ≠
      f (planePoint x (direction y) (direction z) p.1 p.2))
    (fun p : F × F => planeRowReadback L g x y z p.1 p.2 ≠
      f (planePoint x (direction y) (direction z) p.1 p.2))
  rw [hrowEq] at hrow
  rw [hcolEq] at hcol
  linarith

end PlaneEvents

/-! ## (e) The punchline: the two line polynomials agree at the plane origin

GLRSW, proof of Lemma A.8.  Once a bidegree-`(d,d)` polynomial `Q` is known to agree with
the column readbacks on more than `d` points of the plane's column `b = 0`, and with the row
readbacks on more than `d` points of its row `a = 0`, univariate rigidity forces both line
polynomials through the origin to take the value `Q(0,0)` there. -/

section Origin

variable [DecidableEq F] {m : ℕ} {Y : Type*} {direction : Y → (Fin m → F)}

omit [Fintype F] [DecidableEq F] in
/-- **(e)** The two line polynomials through the common origin `x` agree there. -/
theorem lineReadback_origin_eq_of_common
    (L : LineSystem direction) (g : L.Line → Polynomial F) {d : ℕ}
    (hdeg : ∀ ℓ, (g ℓ).natDegree ≤ d) (x : Fin m → F) (y z : Y)
    (Q : MvPolynomial (Fin 2) F)
    (hQ₀ : MvPolynomial.degreeOf 0 Q ≤ d) (hQ₁ : MvPolynomial.degreeOf 1 Q ≤ d)
    {Scol Srow : Finset F} (hScol : d < Scol.card) (hSrow : d < Srow.card)
    (hcol : ∀ a ∈ Scol, planeColReadback L g x y z a 0 = MvPolynomial.eval ![a, 0] Q)
    (hrow : ∀ b ∈ Srow, planeRowReadback L g x y z 0 b = MvPolynomial.eval ![0, b] Q) :
    lineReadback L g (L.through x y) x = lineReadback L g (L.through x z) x := by
  obtain ⟨p, hp, hpe⟩ := exists_linePoly_through L g hdeg x y
  obtain ⟨q, hq, hqe⟩ := exists_linePoly_through L g hdeg x z
  have hpcol : ∀ a : F, p.eval a = planeColReadback L g x y z a 0 := by
    intro a
    rw [hpe a, planeColReadback]
    simp
  have hqrow : ∀ b : F, q.eval b = planeRowReadback L g x y z 0 b := by
    intro b
    rw [hqe b, planeRowReadback]
    simp
  have hp0 : p.eval 0 = MvPolynomial.eval ![(0 : F), 0] Q :=
    eval_eq_of_slice_agree_fst hQ₀ hp hScol
      (fun a ha => by rw [hpcol a]; exact hcol a ha) 0
  have hq0 : q.eval 0 = MvPolynomial.eval ![(0 : F), 0] Q :=
    eval_eq_of_slice_agree_snd hQ₁ hq hSrow
      (fun b hb => by rw [hqrow b]; exact hrow b hb) 0
  have hpx : p.eval 0 = lineReadback L g (L.through x y) x := by
    rw [hpe 0, linePoint_zero]
  have hqx : q.eval 0 = lineReadback L g (L.through x z) x := by
    rw [hqe 0, linePoint_zero]
  rw [← hpx, ← hqx, hp0, hq0]

end Origin

/-! ## (d') The sharper Polishchuk–Spielman argument, at the paper's own `3·d ≤ |𝔽|`

`exists_planeCommonPolynomial` above uses the *packaged* theorem
`PCP.BenSassonSudan.polishchukSpielman_bivariateTheorem`, whose threshold
`2·(d/|A| + e/|B| + γ) < 1` forces `5·d ≤ |𝔽|`.  GLRSW instead use the two underlying
Polishchuk–Spielman lemmas directly, both of which are proved in the
module `PCP.BenSassonSudan.Bivariate.Testing`:

* [PS94, Lemma 3] = `PCP.BenSassonSudan.ps_exists_bivariate_mismatch_locator_exact`;
* [PS94, Lemma 8] = `PCP.BenSassonSudan.ps_global_resultant_divisibility`, with threshold
  `d/|A| + e/|B| + u/|A| + v/|B| < 1`.

At `A = B = univ` and a locator parameter just above `1/10` (so `u = v = ⌊|𝔽|/10⌋`) the
divisibility threshold reads `2d/|𝔽| + 2u/|𝔽| < 1`, and the paper's own `3·d ≤ |𝔽|` gives
`2d/|𝔽| ≤ 2/3` while `2u/|𝔽| ≤ 1/5`.  `psDivisibilityThreshold_of_three_mul_le` proves this in
the weaker form `9·u ≤ |𝔽|` that both `⌊|𝔽|/9⌋` and `⌊|𝔽|/10⌋` satisfy. -/

section SharpThreshold

variable [DecidableEq F]

omit [DecidableEq F] in
/-- The locator's degrees at `γ = 1/9` satisfy `9·u ≤ |𝔽|`. -/
theorem psLocatorDegree_le : 9 * Nat.floor ((1 / 9 : ℝ) * (Fintype.card F : ℝ)) ≤
    Fintype.card F := by
  have hle : (Nat.floor ((1 / 9 : ℝ) * (Fintype.card F : ℝ)) : ℝ) ≤
      (1 / 9 : ℝ) * (Fintype.card F : ℝ) := Nat.floor_le (by positivity)
  have : (9 : ℝ) * (Nat.floor ((1 / 9 : ℝ) * (Fintype.card F : ℝ)) : ℝ) ≤
      (Fintype.card F : ℝ) := by linarith
  exact_mod_cast this

omit [DecidableEq F] in
/-- **The Polishchuk–Spielman divisibility threshold holds at the paper's `3·d ≤ |𝔽|`.**

This is the arithmetic that makes GLRSW's argument work where the packaged bivariate theorem does
not: `2d/|𝔽| + u/|𝔽| + v/|𝔽| ≤ 2/3 + 1/9 + 1/9 = 8/9 < 1`. -/
theorem psDivisibilityThreshold_of_three_mul_le {d u v : ℕ} (hd : 3 * d ≤ Fintype.card F)
    (hu : 9 * u ≤ Fintype.card F) (hv : 9 * v ≤ Fintype.card F) :
    (d : ℝ) / (((Finset.univ : Finset F)).card : ℝ) +
        (d : ℝ) / (((Finset.univ : Finset F)).card : ℝ) +
        (u : ℝ) / (((Finset.univ : Finset F)).card : ℝ) +
        (v : ℝ) / (((Finset.univ : Finset F)).card : ℝ) < 1 := by
  have hcard : ((Finset.univ : Finset F)).card = Fintype.card F := Finset.card_univ
  have hpos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  have hd' : (3 : ℝ) * (d : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hd
  have hu' : (9 : ℝ) * (u : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hu
  have hv' : (9 : ℝ) * (v : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hv
  have hdr : (d : ℝ) / (Fintype.card F : ℝ) ≤ 1 / 3 := by
    rw [div_le_div_iff₀ hpos (by norm_num : (0:ℝ) < 3)]; linarith
  have hur : (u : ℝ) / (Fintype.card F : ℝ) ≤ 1 / 9 := by
    rw [div_le_div_iff₀ hpos (by norm_num : (0:ℝ) < 9)]; linarith
  have hvr : (v : ℝ) / (Fintype.card F : ℝ) ≤ 1 / 9 := by
    rw [div_le_div_iff₀ hpos (by norm_num : (0:ℝ) < 9)]; linarith
  rw [hcard]
  linarith

/-! ### The locator parameter

The locator lemma needs `Pr[R ≠ C] < γ²`, so the available bound `Pr[R ≠ C] ≤ 1/100` forces
`γ > 1/10` *strictly*; the row/column counts below need `10·⌊γ·|𝔽|⌋ ≤ |𝔽|`.  No **constant** `γ`
does both (`γ = 1/9` gives only `8/9` of the rows, and `γ = 1/10` is not `> 1/10`), so `γ` is
taken to depend on `|𝔽|`: `psSharpGamma F = (⌊|𝔽|/10⌋ + 19/20)/|𝔽|`, whose product with `|𝔽|`
has floor exactly `⌊|𝔽|/10⌋`. -/

/-- The Polishchuk–Spielman locator parameter used by the sharp argument:
`γ = (⌊|𝔽|/10⌋ + 19/20)/|𝔽|`. -/
def psSharpGamma (F : Type*) [Fintype F] : ℝ :=
  (((Fintype.card F / 10 : ℕ) : ℝ) + 19 / 20) / (Fintype.card F : ℝ)

omit [DecidableEq F] in
/-- `γ·|𝔽| = ⌊|𝔽|/10⌋ + 19/20`. -/
theorem psSharpGamma_mul_card :
    psSharpGamma F * (Fintype.card F : ℝ) = ((Fintype.card F / 10 : ℕ) : ℝ) + 19 / 20 := by
  have h : (Fintype.card F : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
    exact ne_of_gt this
  rw [psSharpGamma, div_mul_cancel₀ _ h]

omit [DecidableEq F] in
/-- The locator parameter is positive. -/
theorem psSharpGamma_pos : 0 < psSharpGamma F := by
  have hN : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
  exact div_pos (by positivity) hN

omit [DecidableEq F] in
/-- The locator parameter is **strictly** above `1/10`, which is what makes the `1/100`
disagreement bound admissible for `ps_exists_bivariate_mismatch_locator_exact`. -/
theorem one_div_ten_lt_psSharpGamma : 1 / 10 < psSharpGamma F := by
  have hN : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
  have hle : Fintype.card F ≤ 10 * (Fintype.card F / 10) + 9 := by omega
  have hle' : (Fintype.card F : ℝ) ≤ 10 * ((Fintype.card F / 10 : ℕ) : ℝ) + 9 := by
    exact_mod_cast hle
  rw [psSharpGamma, lt_div_iff₀ hN]
  linarith

omit [DecidableEq F] in
/-- Consequently `1/100 < γ²`. -/
theorem one_div_hundred_lt_psSharpGamma_sq : 1 / 100 < psSharpGamma F ^ 2 := by
  have h := one_div_ten_lt_psSharpGamma (F := F)
  nlinarith [h]

omit [DecidableEq F] in
/-- The locator degrees the exact locator lemma returns are `u = v = ⌊|𝔽|/10⌋`. -/
theorem psSharpGamma_floor :
    Nat.floor (psSharpGamma F * (((Finset.univ : Finset F)).card : ℝ)) = Fintype.card F / 10 := by
  have hcard : ((Finset.univ : Finset F)).card = Fintype.card F := Finset.card_univ
  rw [hcard, psSharpGamma_mul_card, Nat.floor_eq_iff (by positivity)]
  constructor
  · linarith
  · linarith

omit [DecidableEq F] in
/-- **Row counting.**  The rows on which the locator's `Y`-slice does not vanish identically are
all but at most `degreeOf 0 E` many, so any set containing them all covers at least a `9/10`
fraction of `𝔽` as soon as `10·u ≤ |𝔽|`. -/
theorem card_ge_of_forall_sliceY_ne_zero {E : MvPolynomial (Fin 2) F} (hE : E ≠ 0) {u : ℕ}
    (hE₀ : MvPolynomial.degreeOf 0 E ≤ u) (hu : 10 * u ≤ Fintype.card F)
    {I : Finset F} (hI : ∀ a : F, PCP.BenSassonSudan.psAgreementSliceY a E ≠ 0 → a ∈ I) :
    9 * Fintype.card F ≤ 10 * I.card := by
  classical
  set S : Finset F :=
    Finset.univ.filter (fun a : F => PCP.BenSassonSudan.psAgreementSliceY a E = 0) with hS
  have hbad : S.card ≤ u :=
    le_trans (PCP.BenSassonSudan.ps_sliceY_zero_card_le_degree S E hE
      (fun a ha => (Finset.mem_filter.mp ha).2)) hE₀
  have hsub : (Finset.univ : Finset F) \ S ⊆ I := by
    intro a ha
    rw [Finset.mem_sdiff, hS, Finset.mem_filter] at ha
    exact hI a (fun h => ha.2 ⟨Finset.mem_univ a, h⟩)
  have hle : (Finset.univ \ S).card ≤ I.card := Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ] at hle
  omega

omit [DecidableEq F] in
/-- **Column counting**, the mirror image of `card_ge_of_forall_sliceY_ne_zero`. -/
theorem card_ge_of_forall_sliceX_ne_zero {E : MvPolynomial (Fin 2) F} (hE : E ≠ 0) {v : ℕ}
    (hE₁ : MvPolynomial.degreeOf 1 E ≤ v) (hv : 10 * v ≤ Fintype.card F)
    {I : Finset F} (hI : ∀ b : F, PCP.BenSassonSudan.psAgreementSliceX b E ≠ 0 → b ∈ I) :
    9 * Fintype.card F ≤ 10 * I.card := by
  classical
  set S : Finset F :=
    Finset.univ.filter (fun b : F => PCP.BenSassonSudan.psAgreementSliceX b E = 0) with hS
  have hbad : S.card ≤ v :=
    le_trans (PCP.BenSassonSudan.ps_sliceX_zero_card_le_degree S E hE
      (fun b hb => (Finset.mem_filter.mp hb).2)) hE₁
  have hsub : (Finset.univ : Finset F) \ S ⊆ I := by
    intro b hb
    rw [Finset.mem_sdiff, hS, Finset.mem_filter] at hb
    exact hI b (fun h => hb.2 ⟨Finset.mem_univ b, h⟩)
  have hle : (Finset.univ \ S).card ≤ I.card := Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ] at hle
  omega

/-- **The sharp Polishchuk–Spielman step on the grid `𝔽 × 𝔽`.**

This is the whole GLRSW chain, in `PCP.BenSassonSudan` vocabulary and with no plane language:

* the locator `E` at `γ = psSharpGamma F` (`ps_exists_bivariate_mismatch_locator_exact`), of
  bidegree exactly `(u, u)` with `u = ⌊|𝔽|/10⌋`;
* the interpolant `P` of bidegree `(d+u, d+u)` agreeing with `R·E` and with `C·E` on the grid
  (`ps_exists_common_product`) — the low-bidegree interpolant is extracted from the *row* slices of
  `C·E` and checked against the *column* slices of `R·E`;
* `E ∣ P` (`ps_global_resultant_divisibility`, threshold from
  `psDivisibilityThreshold_of_three_mul_le`) and the quotient's degree bounds
  (`ps_quotient_degree_bounds`);
* on any row `a` with `psAgreementSliceY a E ≠ 0` the slice identity
  `sliceY a E · sliceY a Q = sliceY a C · sliceY a E` cancels, giving `Q = C` on that whole row,
  and dually for columns. -/
theorem exists_gridCommonPolynomial_of_three_mul {d : ℕ} (hd : 3 * d ≤ Fintype.card F)
    (R C : MvPolynomial (Fin 2) F)
    (hR₀ : MvPolynomial.degreeOf 0 R ≤ d)
    (hC₁ : MvPolynomial.degreeOf 1 C ≤ d)
    (hdis : eventProb (fun p : F × F =>
      MvPolynomial.eval ![p.1, p.2] R ≠ MvPolynomial.eval ![p.1, p.2] C) ≤ 1 / 100) :
    ∃ (Q : MvPolynomial (Fin 2) F) (Irow Icol : Finset F),
      MvPolynomial.degreeOf 0 Q ≤ d ∧ MvPolynomial.degreeOf 1 Q ≤ d ∧
      9 * Fintype.card F ≤ 10 * Irow.card ∧ 9 * Fintype.card F ≤ 10 * Icol.card ∧
      (∀ a ∈ Irow, ∀ b : F, MvPolynomial.eval ![a, b] C = MvPolynomial.eval ![a, b] Q) ∧
      (∀ b ∈ Icol, ∀ a : F, MvPolynomial.eval ![a, b] R = MvPolynomial.eval ![a, b] Q) := by
  classical
  have hcard : ((Finset.univ : Finset F)).card = Fintype.card F := Finset.card_univ
  have hNpos : 0 < Fintype.card F := Fintype.card_pos
  set u : ℕ := Fintype.card F / 10 with hu_def
  have hu10 : 10 * u ≤ Fintype.card F := by omega
  -- (i) the mismatch locator, at `γ = psSharpGamma F`
  have hdis' : Probability.eventProb (fun p :
      {a : F // a ∈ (Finset.univ : Finset F)} × {b : F // b ∈ (Finset.univ : Finset F)} =>
      PCP.BenSassonSudan.psBivariateEval (Finset.univ : Finset F) Finset.univ R p ≠
        PCP.BenSassonSudan.psBivariateEval (Finset.univ : Finset F) Finset.univ C p) <
      psSharpGamma F ^ 2 := by
    rw [eventProb_equiv (planeCoordEquiv F) _
      (fun p : F × F => MvPolynomial.eval ![p.1, p.2] R ≠ MvPolynomial.eval ![p.1, p.2] C)
      (fun p => by simp [PCP.BenSassonSudan.psBivariateEval])]
    exact lt_of_le_of_lt hdis one_div_hundred_lt_psSharpGamma_sq
  obtain ⟨E, hE, hE₀eq, hE₁eq, hEvanish⟩ :=
    PCP.BenSassonSudan.ps_exists_bivariate_mismatch_locator_exact (Finset.univ : Finset F) Finset.univ
      Finset.univ_nonempty Finset.univ_nonempty (psSharpGamma F) R C psSharpGamma_pos hdis'
  rw [psSharpGamma_floor] at hE₀eq hE₁eq
  have hdu : d + u < ((Finset.univ : Finset F)).card := by rw [hcard]; omega
  -- (ii) the interpolant `P` of bidegree `(d+u, d+u)`
  obtain ⟨P, hP₀, hP₁, hPRE, hPCE⟩ :=
    PCP.BenSassonSudan.ps_exists_common_product (Finset.univ : Finset F) Finset.univ d d u u hdu
      R C E hR₀ hC₁ hE₀eq.le hE₁eq.le hEvanish
  obtain ⟨hrow, hcol⟩ := PCP.BenSassonSudan.ps_common_product_locator_divisibility
    (Finset.univ : Finset F) Finset.univ d d u u hdu hdu P R C E hR₀ hC₁ hE₀eq.le hE₁eq.le
      hP₀ hP₁ hPRE hPCE
  -- (iii) divisibility and the quotient
  have hglobal := psDivisibilityThreshold_of_three_mul_le (F := F) (d := d) (u := u) (v := u)
    hd (by omega) (by omega)
  obtain ⟨Q, hPQ, hQ₀, hQ₁⟩ := PCP.BenSassonSudan.ps_quotient_degree_bounds d d u u P E hE hE₀eq hE₁eq
    hP₀ hP₁ (PCP.BenSassonSudan.ps_global_resultant_divisibility (Finset.univ : Finset F) Finset.univ
      Finset.univ_nonempty Finset.univ_nonempty d d u u P E hE hP₀ hP₁ hE₀eq hE₁eq hrow hcol
      hglobal)
  obtain ⟨hXeq, hYeq⟩ := PCP.BenSassonSudan.ps_common_product_slice_equalities
    (Finset.univ : Finset F) Finset.univ d d u u hdu hdu P R C E hR₀ hC₁ hE₀eq.le hE₁eq.le
      hP₀ hP₁ hPRE hPCE
  refine ⟨Q, Finset.univ.filter (fun a : F => PCP.BenSassonSudan.psAgreementSliceY a E ≠ 0),
    Finset.univ.filter (fun b : F => PCP.BenSassonSudan.psAgreementSliceX b E ≠ 0), hQ₀, hQ₁,
    card_ge_of_forall_sliceY_ne_zero hE hE₀eq.le hu10
      (fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩),
    card_ge_of_forall_sliceX_ne_zero hE hE₁eq.le hu10
      (fun b hb => Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩), ?_, ?_⟩
  · intro a ha b
    have hane : PCP.BenSassonSudan.psAgreementSliceY a E ≠ 0 := (Finset.mem_filter.mp ha).2
    have h1 := hYeq ⟨a, Finset.mem_univ a⟩
    rw [hPQ, PCP.BenSassonSudan.psAgreementSliceY_mul, PCP.BenSassonSudan.psAgreementSliceY_mul] at h1
    have h2 : PCP.BenSassonSudan.psAgreementSliceY a Q = PCP.BenSassonSudan.psAgreementSliceY a C :=
      mul_left_cancel₀ hane (by rw [h1, mul_comm])
    have h3 := congrArg (fun p : Polynomial F => p.eval b) h2
    simp only [PCP.BenSassonSudan.psAgreementSliceY_eval] at h3
    exact h3.symm
  · intro b hb a
    have hbne : PCP.BenSassonSudan.psAgreementSliceX b E ≠ 0 := (Finset.mem_filter.mp hb).2
    have h1 := hXeq ⟨b, Finset.mem_univ b⟩
    rw [hPQ, PCP.BenSassonSudan.psAgreementSliceX_mul, PCP.BenSassonSudan.psAgreementSliceX_mul] at h1
    have h2 : PCP.BenSassonSudan.psAgreementSliceX b Q = PCP.BenSassonSudan.psAgreementSliceX b R :=
      mul_left_cancel₀ hbne (by rw [h1, mul_comm])
    have h3 := congrArg (fun p : Polynomial F => p.eval a) h2
    simp only [PCP.BenSassonSudan.psAgreementSliceX_eval] at h3
    exact h3.symm

/-- **(d') The Polishchuk–Spielman step at `3·d ≤ |𝔽|`.**

GLRSW's argument, on a plane: build the locator `E` at `γ = psSharpGamma F` from the `1/100`
disagreement bound, form the grid product `P = E·R = E·C`, and apply the divisibility lemma to
obtain `Q` of bidegree `(d,d)` agreeing with the row readbacks on every row where the locator's
slice does not vanish identically — at least a `9/10` fraction of rows, and likewise of columns.
The work is done by `exists_gridCommonPolynomial_of_three_mul`; here it is only transported along
the plane assemblies. -/
theorem exists_planeCommonPolynomial_of_three_mul {m : ℕ} {Y : Type*}
    {direction : Y → (Fin m → F)}
    (L : LineSystem direction) (g : L.Line → Polynomial F) {d : ℕ}
    (hdeg : ∀ ℓ, (g ℓ).natDegree ≤ d) (x : Fin m → F) (y z : Y)
    (hd : 3 * d ≤ Fintype.card F)
    (hdis : eventProb (fun p : F × F =>
      planeColReadback L g x y z p.1 p.2 ≠ planeRowReadback L g x y z p.1 p.2) ≤ 1 / 100) :
    ∃ (Q : MvPolynomial (Fin 2) F) (Irow Icol : Finset F),
      MvPolynomial.degreeOf 0 Q ≤ d ∧ MvPolynomial.degreeOf 1 Q ≤ d ∧
      9 * Fintype.card F ≤ 10 * Irow.card ∧ 9 * Fintype.card F ≤ 10 * Icol.card ∧
      (∀ a ∈ Irow, ∀ b : F, planeRowReadback L g x y z a b = MvPolynomial.eval ![a, b] Q) ∧
      (∀ b ∈ Icol, ∀ a : F, planeColReadback L g x y z a b = MvPolynomial.eval ![a, b] Q) := by
  classical
  obtain ⟨R, hR₀, _, hRe⟩ := exists_planeColAssembly L g hdeg x y z
  obtain ⟨C, _, hC₁, hCe⟩ := exists_planeRowAssembly L g hdeg x y z
  have hdis' : eventProb (fun p : F × F =>
      MvPolynomial.eval ![p.1, p.2] R ≠ MvPolynomial.eval ![p.1, p.2] C) ≤ 1 / 100 := by
    simpa only [hRe, hCe] using hdis
  obtain ⟨Q, Irow, Icol, hQ₀, hQ₁, hIrow, hIcol, hrow, hcol⟩ :=
    exists_gridCommonPolynomial_of_three_mul hd R C hR₀ hC₁ hdis'
  refine ⟨Q, Irow, Icol, hQ₀, hQ₁, hIrow, hIcol, ?_, ?_⟩
  · intro a ha b
    rw [← hCe a b]
    exact hrow a ha b
  · intro b hb a
    rw [← hRe a b]
    exact hcol b hb a

end SharpThreshold

/-! ## Reindexing lemmas for the union bound over `𝔽^m × T' × T'`

The four events of Claim A.10 live on the triple sample space `𝔽^m × T' × T'`, while
`sampling_lemma_lineEventDensity` bounds an event on `Y × 𝔽^m` (the direction ranges over *all*
of `Y`).  Two generic steps connect the two:

* restricting the direction from `Y` to `T'` costs the factor `|Y|/|T'| ≤ 4`
  (`avg_subtype_le`, `eventProb_subtype_prod_le`), as in GLRSW's proof of Claim A.10;
* the *other* direction is held fixed and averaged over at the end
  (`eventProb_prod_le_of_right_fiber_bound`) — this is their "by taking the expectation over
  `y₂`". -/

section Plumbing

variable {Y : Type*} [Fintype Y] [Nonempty Y]

omit [Field F] [Fintype F] in
/-- Reordering a triple sample space so that the *last* coordinate becomes outermost. -/
def rotateLastEquiv (Ω A B : Type*) : Ω × A × B ≃ B × A × Ω where
  toFun s := (s.2.2, s.2.1, s.1)
  invFun t := (t.2.2, t.2.1, t.1)
  left_inv _ := rfl
  right_inv _ := rfl

omit [Field F] [Fintype F] in
/-- Reordering a triple sample space so that the *middle* coordinate becomes outermost. -/
def rotateMidEquiv (Ω A B : Type*) : Ω × A × B ≃ A × B × Ω where
  toFun s := (s.2.1, s.2.2, s.1)
  invFun t := (t.2.2, t.1, t.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

omit [Field F] [Fintype F] in
/-- **Restriction to a subset of directions.**  A nonnegative function whose average over `Y` is
at most `c` has average at most `4·c` over a subset `T` with `|Y| ≤ 4·|T|`.  This is the
`|S|/|T'| ≤ 4` step of GLRSW's proof of Claim A.10. -/
theorem avg_subtype_le {T : Finset Y} (hT : T.Nonempty)
    (hcard : (Fintype.card Y : ℝ) ≤ 4 * (T.card : ℝ))
    (φ : Y → ℝ) (hφ : ∀ y, 0 ≤ φ y) {c : ℝ} (hc : 0 ≤ c) (h : Probability.avg φ ≤ c) :
    Probability.avg (fun y : {y : Y // y ∈ T} => φ y.1) ≤ 4 * c := by
  classical
  have hTpos : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hT
  have hYpos : (0 : ℝ) < (Fintype.card Y : ℝ) := by exact_mod_cast Fintype.card_pos
  have hcardT : Fintype.card {y : Y // y ∈ T} = T.card := Fintype.card_coe T
  have hsum : (∑ y : {y : Y // y ∈ T}, φ y.1) = ∑ y ∈ T, φ y := Finset.sum_coe_sort T φ
  have hle : (∑ y ∈ T, φ y) ≤ ∑ y : Y, φ y :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) fun y _ _ => hφ y
  have hglob : (∑ y : Y, φ y) ≤ c * (Fintype.card Y : ℝ) := by
    have h' := h
    unfold Probability.avg at h'
    rw [div_le_iff₀ hYpos] at h'
    linarith
  have hmul : c * (Fintype.card Y : ℝ) ≤ c * (4 * (T.card : ℝ)) :=
    mul_le_mul_of_nonneg_left hcard hc
  unfold Probability.avg
  rw [hcardT, hsum, div_le_iff₀ hTpos]
  linarith

omit [Field F] [Fintype F] in
/-- The product form of `avg_subtype_le`: restricting the first coordinate of a product sample
space to `T` costs a factor `4`. -/
theorem eventProb_subtype_prod_le {Ω : Type*} [Fintype Ω] {T : Finset Y} (hT : T.Nonempty)
    (hcard : (Fintype.card Y : ℝ) ≤ 4 * (T.card : ℝ))
    (E : Y → Ω → Prop) {c : ℝ} (hc : 0 ≤ c)
    (h : eventProb (fun s : Y × Ω => E s.1 s.2) ≤ c) :
    eventProb (fun s : {y : Y // y ∈ T} × Ω => E s.1.1 s.2) ≤ 4 * c := by
  classical
  rw [eventProb_prod_eq_avg_right]
  rw [eventProb_prod_eq_avg_right] at h
  exact avg_subtype_le hT hcard (fun y => eventProb fun ω : Ω => E y ω)
    (fun _ => eventProb_nonneg _) hc h

end Plumbing

/-! ## The general Sampling-Lemma failure bound for a line density

`claimA10_line_failure_le` is the instance of this bound at `μ = γ`, `ε = 1/400`, `τ = 1/200`.
Items (c) and (d) need it at the *plane* bad set, where `μ = 2¹⁰·γ` and the threshold is `1/500`;
stating it once with free parameters serves both. -/

section GeneralFailure

variable [DecidableEq F] {m : ℕ} {Y : Type*} [Fintype Y] [Nonempty Y]
  {direction : Y → (Fin m → F)}

/-- **The Sampling-Lemma failure bound for a line density, with free parameters.**

If `B` has density at most `μ` and `μ + ε ≤ τ`, then a random line has `B`-density above `τ`
with probability at most `(1/|𝔽| + λ)·μ/ε²`. -/
theorem lineDensity_failure_le (B : (Fin m → F) → Prop) {lambda μ ε τ : ℝ}
    (hbias : PCP.BGHSV04.finiteFieldSmallBias direction lambda) (hlambda : 0 ≤ lambda)
    (hB : eventProb B ≤ μ) (hε : 0 < ε) (hτ : μ + ε ≤ τ) :
    eventProb (fun s : Y × (Fin m → F) =>
        ¬ lineEventDensity B s.2 (direction s.1) ≤ τ) ≤
      (1 / (Fintype.card F : ℝ) + lambda) * μ / ε ^ (2 : ℕ) := by
  classical
  have hfac : (0 : ℝ) ≤ 1 / (Fintype.card F : ℝ) + lambda := by
    have : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
    positivity
  have hmono : eventProb (fun s : Y × (Fin m → F) =>
      ¬ lineEventDensity B s.2 (direction s.1) ≤ τ) ≤
      eventProb (fun s : Y × (Fin m → F) =>
        ε < |lineEventDensity B s.2 (direction s.1) - eventProb B|) := by
    refine eventProb_mono fun s hs => ?_
    have hs' : τ < lineEventDensity B s.2 (direction s.1) := lt_of_not_ge hs
    refine lt_of_lt_of_le ?_ (le_abs_self _)
    linarith
  refine hmono.trans ((sampling_lemma_lineEventDensity B direction hbias hlambda hε).trans ?_)
  have hε2 : (0 : ℝ) < ε ^ (2 : ℕ) := by positivity
  have hnum : (1 / (Fintype.card F : ℝ) + lambda) * eventProb B ≤
      (1 / (Fintype.card F : ℝ) + lambda) * μ := mul_le_mul_of_nonneg_left hB hfac
  exact div_le_div_of_nonneg_right hnum hε2.le

/-- **One Claim A.10 line event on the triple sample space `𝔽^m × T × T`, with the *last*
direction held fixed** — the shape of items (a) and (c), where the bad set is indexed by the
second direction and the random line runs in the first.  The factor `4` is the restriction from
`Y` to `T`. -/
theorem eventProb_triple_last_le {T : Finset Y} (hT : T.Nonempty)
    (hcard : (Fintype.card Y : ℝ) ≤ 4 * (T.card : ℝ))
    (Bfam : Y → (Fin m → F) → Prop) {lambda μ ε τ : ℝ}
    (hbias : PCP.BGHSV04.finiteFieldSmallBias direction lambda) (hlambda : 0 ≤ lambda)
    (hμ : 0 ≤ μ) (hε : 0 < ε) (hτ : μ + ε ≤ τ)
    (hB : ∀ w ∈ T, eventProb (Bfam w) ≤ μ) :
    eventProb (fun s : (Fin m → F) × {y : Y // y ∈ T} × {y : Y // y ∈ T} =>
        ¬ lineEventDensity (Bfam s.2.2.1) s.1 (direction s.2.1.1) ≤ τ) ≤
      4 * ((1 / (Fintype.card F : ℝ) + lambda) * μ / ε ^ (2 : ℕ)) := by
  classical
  have : Nonempty {y : Y // y ∈ T} := ⟨⟨hT.choose, hT.choose_spec⟩⟩
  have hFpos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  have hfac : (0 : ℝ) ≤ 1 / (Fintype.card F : ℝ) + lambda := by positivity
  have hc : (0 : ℝ) ≤ (1 / (Fintype.card F : ℝ) + lambda) * μ / ε ^ (2 : ℕ) :=
    div_nonneg (mul_nonneg hfac hμ) (by positivity)
  rw [eventProb_equiv (rotateLastEquiv (Fin m → F) {y : Y // y ∈ T} {y : Y // y ∈ T})
    (fun s : (Fin m → F) × {y : Y // y ∈ T} × {y : Y // y ∈ T} =>
      ¬ lineEventDensity (Bfam s.2.2.1) s.1 (direction s.2.1.1) ≤ τ)
    (fun t : {y : Y // y ∈ T} × {y : Y // y ∈ T} × (Fin m → F) =>
      ¬ lineEventDensity (Bfam t.1.1) t.2.2 (direction t.2.1.1) ≤ τ)
    (fun _ => Iff.rfl)]
  refine eventProb_prod_le_of_right_fiber_bound _ fun w => ?_
  exact eventProb_subtype_prod_le hT hcard
    (fun y (ω : Fin m → F) => ¬ lineEventDensity (Bfam w.1) ω (direction y) ≤ τ) hc
    (lineDensity_failure_le (Bfam w.1) hbias hlambda (hB w.1 w.2) hε hτ)

/-- **The mirror image of `eventProb_triple_last_le`**, with the *middle* direction held fixed —
the shape of items (b) and (d). -/
theorem eventProb_triple_mid_le {T : Finset Y} (hT : T.Nonempty)
    (hcard : (Fintype.card Y : ℝ) ≤ 4 * (T.card : ℝ))
    (Bfam : Y → (Fin m → F) → Prop) {lambda μ ε τ : ℝ}
    (hbias : PCP.BGHSV04.finiteFieldSmallBias direction lambda) (hlambda : 0 ≤ lambda)
    (hμ : 0 ≤ μ) (hε : 0 < ε) (hτ : μ + ε ≤ τ)
    (hB : ∀ w ∈ T, eventProb (Bfam w) ≤ μ) :
    eventProb (fun s : (Fin m → F) × {y : Y // y ∈ T} × {y : Y // y ∈ T} =>
        ¬ lineEventDensity (Bfam s.2.1.1) s.1 (direction s.2.2.1) ≤ τ) ≤
      4 * ((1 / (Fintype.card F : ℝ) + lambda) * μ / ε ^ (2 : ℕ)) := by
  classical
  have : Nonempty {y : Y // y ∈ T} := ⟨⟨hT.choose, hT.choose_spec⟩⟩
  have hFpos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  have hfac : (0 : ℝ) ≤ 1 / (Fintype.card F : ℝ) + lambda := by positivity
  have hc : (0 : ℝ) ≤ (1 / (Fintype.card F : ℝ) + lambda) * μ / ε ^ (2 : ℕ) :=
    div_nonneg (mul_nonneg hfac hμ) (by positivity)
  rw [eventProb_equiv (rotateMidEquiv (Fin m → F) {y : Y // y ∈ T} {y : Y // y ∈ T})
    (fun s : (Fin m → F) × {y : Y // y ∈ T} × {y : Y // y ∈ T} =>
      ¬ lineEventDensity (Bfam s.2.1.1) s.1 (direction s.2.2.1) ≤ τ)
    (fun t : {y : Y // y ∈ T} × {y : Y // y ∈ T} × (Fin m → F) =>
      ¬ lineEventDensity (Bfam t.1.1) t.2.2 (direction t.2.1.1) ≤ τ)
    (fun _ => Iff.rfl)]
  refine eventProb_prod_le_of_right_fiber_bound _ fun w => ?_
  exact eventProb_subtype_prod_le hT hcard
    (fun y (ω : Fin m → F) => ¬ lineEventDensity (Bfam w.1) ω (direction y) ≤ τ) hc
    (lineDensity_failure_le (Bfam w.1) hbias hlambda (hB w.1 w.2) hε hτ)

end GeneralFailure

/-! ## Items (c), (d) and (14) with free thresholds

`planeRowDisagreementDensity_le`, `planeColDisagreementDensity_le` and
`eventProb_rowColDisagree_le` above are stated at the paper's constants `1/300 ↦ 1/200 ↦ 1/100`.
The Polishchuk–Spielman step used here needs slightly tighter ones (see
`exists_planeCommonPolynomial`, whose hypothesis `γ < 1/10` forces the plane disagreement below
`1/100`), so the same three arguments are restated with the thresholds left free. -/

section GeneralPlaneEvents

variable [DecidableEq F] {m : ℕ} {Y : Type*} {direction : Y → (Fin m → F)}

/-- **Claim A.10 item (c) with a free threshold.**  A row of the plane contributes at most `2⁻¹⁰`
unless it meets `B̄_z`, so the plane row-disagreement density is at most `2⁻¹⁰ + τ` whenever the
line `ℓ_{x,y}` meets `B̄_z` in at most a `τ` fraction of its points. -/
theorem planeRowDisagreementDensity_le_add
    (L : LineSystem direction) (g : L.Line → Polynomial F) (f : (Fin m → F) → F)
    (x : Fin m → F) (y z : Y) {τ : ℝ}
    (h : lineEventDensity (planeBadSet L g f z) x (direction y) ≤ τ) :
    planeRowDisagreementDensity L g f x y z ≤ 1 / 1024 + τ := by
  classical
  have hEq : planeRowDisagreementDensity L g f x y z =
      Probability.avg (fun i : F => lineDisagreementDensity L g f (x + i • direction y) z) := by
    unfold planeRowDisagreementDensity lineDisagreementDensity
    exact Probability.avg_prod_eq_avg_avg
      (fun (i j : F) => Agreement.propIndicator
        (planeRowReadback L g x y z i j ≠
          f (planePoint x (direction y) (direction z) i j)))
  have hle : Probability.avg (fun i : F => lineDisagreementDensity L g f (x + i • direction y) z) ≤
      Probability.avg (fun i : F => 1 / 1024 +
        Agreement.propIndicator (planeBadSet L g f z (x + i • direction y))) :=
    Probability.avg_le_avg fun i =>
      lineDisagreementDensity_le_add_indicator L g f (x + i • direction y) z
  rw [Probability.avg_const_add] at hle
  have hbad : Probability.avg (fun i : F =>
      Agreement.propIndicator (planeBadSet L g f z (x + i • direction y))) ≤ τ := h
  rw [hEq]
  linarith

/-- **Claim A.10 item (d) with a free threshold**, the column mirror image of
`planeRowDisagreementDensity_le_add`. -/
theorem planeColDisagreementDensity_le_add
    (L : LineSystem direction) (g : L.Line → Polynomial F) (f : (Fin m → F) → F)
    (x : Fin m → F) (y z : Y) {τ : ℝ}
    (h : lineEventDensity (planeBadSet L g f y) x (direction z) ≤ τ) :
    planeColDisagreementDensity L g f x y z ≤ 1 / 1024 + τ := by
  classical
  have hEq : planeColDisagreementDensity L g f x y z =
      Probability.avg (fun j : F => lineDisagreementDensity L g f (x + j • direction z) y) := by
    unfold planeColDisagreementDensity
    rw [← Probability.avg_equiv (Equiv.prodComm F F)]
    refine (Probability.avg_prod_eq_avg_avg
      (fun (j i : F) => Agreement.propIndicator
        (planeColReadback L g x y z i j ≠
          f (planePoint x (direction y) (direction z) i j)))).trans ?_
    refine Probability.avg_eq_of_const fun j => ?_
    refine Probability.avg_eq_of_const fun i => ?_
    rw [planeColReadback, planePoint_eq_linePoint_col]
  have hle : Probability.avg (fun j : F => lineDisagreementDensity L g f (x + j • direction z) y) ≤
      Probability.avg (fun j : F => 1 / 1024 +
        Agreement.propIndicator (planeBadSet L g f y (x + j • direction z))) :=
    Probability.avg_le_avg fun j =>
      lineDisagreementDensity_le_add_indicator L g f (x + j • direction z) y
  rw [Probability.avg_const_add] at hle
  have hbad : Probability.avg (fun j : F =>
      Agreement.propIndicator (planeBadSet L g f y (x + j • direction z))) ≤ τ := h
  rw [hEq]
  linarith

/-- **(14) with free thresholds**: the row and column readbacks disagree on at most the sum of
their disagreement densities with `f`. -/
theorem eventProb_rowColDisagree_le_add
    (L : LineSystem direction) (g : L.Line → Polynomial F) (f : (Fin m → F) → F)
    (x : Fin m → F) (y z : Y) {r c : ℝ}
    (hrow : planeRowDisagreementDensity L g f x y z ≤ r)
    (hcol : planeColDisagreementDensity L g f x y z ≤ c) :
    eventProb (fun p : F × F =>
      planeColReadback L g x y z p.1 p.2 ≠ planeRowReadback L g x y z p.1 p.2) ≤ r + c := by
  classical
  have hrowEq : planeRowDisagreementDensity L g f x y z =
      eventProb (fun p : F × F => planeRowReadback L g x y z p.1 p.2 ≠
        f (planePoint x (direction y) (direction z) p.1 p.2)) := by
    unfold planeRowDisagreementDensity eventProb
    refine Probability.avg_eq_of_const fun p => ?_
    by_cases h : planeRowReadback L g x y z p.1 p.2 =
        f (planePoint x (direction y) (direction z) p.1 p.2) <;>
      simp [Agreement.propIndicator, h]
  have hcolEq : planeColDisagreementDensity L g f x y z =
      eventProb (fun p : F × F => planeColReadback L g x y z p.1 p.2 ≠
        f (planePoint x (direction y) (direction z) p.1 p.2)) := by
    unfold planeColDisagreementDensity eventProb
    refine Probability.avg_eq_of_const fun p => ?_
    by_cases h : planeColReadback L g x y z p.1 p.2 =
        f (planePoint x (direction y) (direction z) p.1 p.2) <;>
      simp [Agreement.propIndicator, h]
  have hmono : eventProb (fun p : F × F =>
      planeColReadback L g x y z p.1 p.2 ≠ planeRowReadback L g x y z p.1 p.2) ≤
      eventProb (fun p : F × F =>
        planeColReadback L g x y z p.1 p.2 ≠
            f (planePoint x (direction y) (direction z) p.1 p.2) ∨
          planeRowReadback L g x y z p.1 p.2 ≠
            f (planePoint x (direction y) (direction z) p.1 p.2)) := by
    refine eventProb_mono fun p hp => ?_
    by_contra hcon
    push Not at hcon
    exact hp (by rw [hcon.1, hcon.2])
  have hor := Probability.eventProb_or_le
    (fun p : F × F => planeColReadback L g x y z p.1 p.2 ≠
      f (planePoint x (direction y) (direction z) p.1 p.2))
    (fun p : F × F => planeRowReadback L g x y z p.1 p.2 ≠
      f (planePoint x (direction y) (direction z) p.1 p.2))
  rw [hrowEq] at hrow
  rw [hcolEq] at hcol
  linarith

end GeneralPlaneEvents

/-! ## From `Q`'s global plane agreement to its individual rows and columns

`exists_planeCommonPolynomial` gives `Q` agreeing with both readbacks outside a small fraction of
the *plane*.  Because a column of `Q` and a column of the column readbacks are both univariate of
degree `≤ d`, a column that disagrees anywhere disagrees on all but `d` of its `|𝔽|` points; so a
small plane-disagreement mass forces all but a small fraction of *whole columns* to agree, and
likewise for rows.  This is the statistical counterpart of GLRSW's `9|𝔽|/10` count in the proof
of Lemma A.8. -/

section SliceCounting

variable [DecidableEq F]

/-- `eventProb` written as the average of a `propIndicator`. -/
theorem eventProb_eq_avg_propIndicator {Ω : Type*} [Fintype Ω] (E : Ω → Prop) :
    eventProb E = Probability.avg (fun ω : Ω => Agreement.propIndicator (E ω)) := by
  classical
  unfold eventProb
  refine Probability.avg_eq_of_const fun ω => ?_
  by_cases h : E ω <;> simp [Agreement.propIndicator, h]

/-- **Univariate rigidity, probabilistically.**  Two distinct polynomials of degree at most `d`
agree at a uniformly random field element with probability at most `d/|𝔽|`. -/
theorem eventProb_eval_eq_le_of_ne {d : ℕ} {p q : Polynomial F}
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) (hne : p ≠ q) :
    eventProb (fun t : F => p.eval t = q.eval t) ≤ (d : ℝ) / (Fintype.card F : ℝ) := by
  classical
  have hsub : p - q ≠ 0 := sub_ne_zero.mpr hne
  have hdeg : (p - q).natDegree ≤ d := (Polynomial.natDegree_sub_le p q).trans (max_le hp hq)
  have h := PCP.polynomial_zero_eventProb_le_natDegree_div_card (p - q) hsub
  have heq : (fun t : F => p.eval t = q.eval t) =
      fun t : F => Polynomial.eval t (p - q) = 0 := by
    funext t
    simp [sub_eq_zero]
  rw [heq]
  refine h.trans (div_le_div_of_nonneg_right (by exact_mod_cast hdeg) ?_)
  have : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  linarith

/-- **All but a `5c/4` fraction of columns agree identically.**

If every column `a ↦ u a b` of the grid function `u` is a polynomial of degree `≤ d`, if `Q` has
first-variable degree `≤ d`, and if `u` disagrees with `Q` on at most a `c` fraction of the grid,
then all but a `5c/4` fraction of columns `b` agree with `Q` at *every* point. -/
theorem eventProb_badColumn_le {d : ℕ} (hd : 5 * d ≤ Fintype.card F)
    (u : F → F → F) (Q : MvPolynomial (Fin 2) F) (hQ₀ : MvPolynomial.degreeOf 0 Q ≤ d)
    (hu : ∀ b : F, ∃ p : Polynomial F, p.natDegree ≤ d ∧ ∀ a : F, p.eval a = u a b)
    {c : ℝ}
    (hdis : eventProb (fun s : F × F => u s.1 s.2 ≠ MvPolynomial.eval ![s.1, s.2] Q) ≤ c) :
    eventProb (fun b : F => ¬ ∀ a : F, u a b = MvPolynomial.eval ![a, b] Q) ≤ 5 / 4 * c := by
  classical
  have hFpos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  have hdF : (d : ℝ) / (Fintype.card F : ℝ) ≤ 1 / 5 := by
    rw [div_le_div_iff₀ hFpos (by norm_num : (0 : ℝ) < 5)]
    have : (5 : ℝ) * (d : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hd
    linarith
  have key : ∀ b : F,
      Agreement.propIndicator (¬ ∀ a : F, u a b = MvPolynomial.eval ![a, b] Q) ≤
        5 / 4 * eventProb (fun a : F => u a b ≠ MvPolynomial.eval ![a, b] Q) := by
    intro b
    by_cases hb : ∀ a : F, u a b = MvPolynomial.eval ![a, b] Q
    · have hnn : (0 : ℝ) ≤ eventProb (fun a : F => u a b ≠ MvPolynomial.eval ![a, b] Q) :=
        eventProb_nonneg _
      have hind : Agreement.propIndicator (¬ ∀ a : F, u a b = MvPolynomial.eval ![a, b] Q) = 0 := by
        unfold Agreement.propIndicator
        exact ite_eq_right (not_not_intro hb)
      rw [hind]
      linarith
    · obtain ⟨p, hp, hpe⟩ := hu b
      have hne : p ≠ sliceFst Q b := by
        intro hEq
        exact hb fun a => by rw [← hpe a, hEq, eval_sliceFst]
      have hagreeEq : (fun a : F => u a b = MvPolynomial.eval ![a, b] Q) =
          fun a : F => p.eval a = (sliceFst Q b).eval a := by
        funext a
        rw [hpe a, eval_sliceFst]
      have hagree : eventProb (fun a : F => u a b = MvPolynomial.eval ![a, b] Q) ≤ 1 / 5 := by
        rw [hagreeEq]
        exact (eventProb_eval_eq_le_of_ne hp ((natDegree_sliceFst_le Q b).trans hQ₀) hne).trans hdF
      have hcomp : eventProb (fun a : F => u a b ≠ MvPolynomial.eval ![a, b] Q) =
          1 - eventProb (fun a : F => u a b = MvPolynomial.eval ![a, b] Q) :=
        Probability.eventProb_not_eq_one_sub _
      have hind : Agreement.propIndicator (¬ ∀ a : F, u a b = MvPolynomial.eval ![a, b] Q) = 1 := by
        unfold Agreement.propIndicator
        exact ite_eq_left hb
      rw [hind, hcomp]
      linarith
  rw [eventProb_eq_avg_propIndicator]
  refine (Probability.avg_le_avg key).trans ?_
  have hfub : Probability.avg (fun b : F =>
      eventProb (fun a : F => u a b ≠ MvPolynomial.eval ![a, b] Q)) =
      eventProb (fun s : F × F => u s.1 s.2 ≠ MvPolynomial.eval ![s.1, s.2] Q) :=
    (eventProb_prod_eq_avg_left
      (fun s : F × F => u s.1 s.2 ≠ MvPolynomial.eval ![s.1, s.2] Q)).symm
  rw [Probability.avg_mul_left, hfub]
  linarith

/-- **All but a `5c/4` fraction of rows agree identically** — the transpose of
`eventProb_badColumn_le`. -/
theorem eventProb_badRow_le {d : ℕ} (hd : 5 * d ≤ Fintype.card F)
    (u : F → F → F) (Q : MvPolynomial (Fin 2) F) (hQ₁ : MvPolynomial.degreeOf 1 Q ≤ d)
    (hu : ∀ a : F, ∃ p : Polynomial F, p.natDegree ≤ d ∧ ∀ b : F, p.eval b = u a b)
    {c : ℝ}
    (hdis : eventProb (fun s : F × F => u s.1 s.2 ≠ MvPolynomial.eval ![s.1, s.2] Q) ≤ c) :
    eventProb (fun a : F => ¬ ∀ b : F, u a b = MvPolynomial.eval ![a, b] Q) ≤ 5 / 4 * c := by
  classical
  have hFpos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  have hdF : (d : ℝ) / (Fintype.card F : ℝ) ≤ 1 / 5 := by
    rw [div_le_div_iff₀ hFpos (by norm_num : (0 : ℝ) < 5)]
    have : (5 : ℝ) * (d : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hd
    linarith
  have key : ∀ a : F,
      Agreement.propIndicator (¬ ∀ b : F, u a b = MvPolynomial.eval ![a, b] Q) ≤
        5 / 4 * eventProb (fun b : F => u a b ≠ MvPolynomial.eval ![a, b] Q) := by
    intro a
    by_cases ha : ∀ b : F, u a b = MvPolynomial.eval ![a, b] Q
    · have hnn : (0 : ℝ) ≤ eventProb (fun b : F => u a b ≠ MvPolynomial.eval ![a, b] Q) :=
        eventProb_nonneg _
      have hind : Agreement.propIndicator (¬ ∀ b : F, u a b = MvPolynomial.eval ![a, b] Q) = 0 := by
        unfold Agreement.propIndicator
        exact ite_eq_right (not_not_intro ha)
      rw [hind]
      linarith
    · obtain ⟨p, hp, hpe⟩ := hu a
      have hne : p ≠ sliceSnd Q a := by
        intro hEq
        exact ha fun b => by rw [← hpe b, hEq, eval_sliceSnd]
      have hagreeEq : (fun b : F => u a b = MvPolynomial.eval ![a, b] Q) =
          fun b : F => p.eval b = (sliceSnd Q a).eval b := by
        funext b
        rw [hpe b, eval_sliceSnd]
      have hagree : eventProb (fun b : F => u a b = MvPolynomial.eval ![a, b] Q) ≤ 1 / 5 := by
        rw [hagreeEq]
        exact (eventProb_eval_eq_le_of_ne hp ((natDegree_sliceSnd_le Q a).trans hQ₁) hne).trans hdF
      have hcomp : eventProb (fun b : F => u a b ≠ MvPolynomial.eval ![a, b] Q) =
          1 - eventProb (fun b : F => u a b = MvPolynomial.eval ![a, b] Q) :=
        Probability.eventProb_not_eq_one_sub _
      have hind : Agreement.propIndicator (¬ ∀ b : F, u a b = MvPolynomial.eval ![a, b] Q) = 1 := by
        unfold Agreement.propIndicator
        exact ite_eq_left ha
      rw [hind, hcomp]
      linarith
  rw [eventProb_eq_avg_propIndicator]
  refine (Probability.avg_le_avg key).trans ?_
  have hfub : Probability.avg (fun a : F =>
      eventProb (fun b : F => u a b ≠ MvPolynomial.eval ![a, b] Q)) =
      eventProb (fun s : F × F => u s.1 s.2 ≠ MvPolynomial.eval ![s.1, s.2] Q) :=
    (eventProb_prod_eq_avg_right
      (fun s : F × F => u s.1 s.2 ≠ MvPolynomial.eval ![s.1, s.2] Q)).symm
  rw [Probability.avg_mul_left, hfub]
  linarith

end SliceCounting

/-! ## The two boundary lines of the plane

Column `b = 0` of the plane is the line `ℓ_{x,y}` and row `a = 0` is `ℓ_{x,z}`; these are the two
lines whose polynomials Lemma 4.4 item 3 must reconcile at the origin.  This section identifies
the readbacks along them, transports Claim A.10 items (a), (b) into that language, and combines
them with the row/column counting above to show that `Q`'s two boundary slices are close to `f`
along the corresponding lines. -/

section Boundary

variable [DecidableEq F] {m : ℕ} {Y : Type*} {direction : Y → (Fin m → F)}

omit [Fintype F] [DecidableEq F] in
/-- Column `b = 0` of the column readbacks is the readback of `ℓ_{x,y}`. -/
theorem planeColReadback_snd_zero (L : LineSystem direction) (g : L.Line → Polynomial F)
    (x : Fin m → F) (y z : Y) (a : F) :
    planeColReadback L g x y z a 0 =
      lineReadback L g (L.through x y) (linePoint x (direction y) a) := by
  rw [planeColReadback, planePoint_snd_zero]
  simp

omit [Fintype F] [DecidableEq F] in
/-- Row `a = 0` of the row readbacks is the readback of `ℓ_{x,z}`. -/
theorem planeRowReadback_fst_zero (L : LineSystem direction) (g : L.Line → Polynomial F)
    (x : Fin m → F) (y z : Y) (b : F) :
    planeRowReadback L g x y z 0 b =
      lineReadback L g (L.through x z) (linePoint x (direction z) b) := by
  rw [planeRowReadback, planePoint_fst_zero]
  simp

omit [Fintype F] [DecidableEq F] in
/-- Row `b = 0` of the row readbacks reads the `z`-line through the point `x + a·y`. -/
theorem planeRowReadback_snd_zero (L : LineSystem direction) (g : L.Line → Polynomial F)
    (x : Fin m → F) (y z : Y) (a : F) :
    planeRowReadback L g x y z a 0 =
      lineReadback L g (L.through (linePoint x (direction y) a) z) (linePoint x (direction y) a) := by
  rw [planeRowReadback, planePoint_snd_zero]
  rfl

omit [Fintype F] [DecidableEq F] in
/-- Column `a = 0` of the column readbacks reads the `y`-line through the point `x + b·z`. -/
theorem planeColReadback_fst_zero (L : LineSystem direction) (g : L.Line → Polynomial F)
    (x : Fin m → F) (y z : Y) (b : F) :
    planeColReadback L g x y z 0 b =
      lineReadback L g (L.through (linePoint x (direction z) b) y) (linePoint x (direction z) b) := by
  rw [planeColReadback, planePoint_fst_zero]
  rfl

omit [Fintype F] [DecidableEq F] in
/-- Every column of the column readbacks is a polynomial of degree `≤ d` in the first plane
coordinate. -/
theorem exists_planeColSlicePoly (L : LineSystem direction) (g : L.Line → Polynomial F) {d : ℕ}
    (hdeg : ∀ ℓ, (g ℓ).natDegree ≤ d) (x : Fin m → F) (y z : Y) (b : F) :
    ∃ p : Polynomial F, p.natDegree ≤ d ∧
      ∀ a : F, p.eval a = planeColReadback L g x y z a b := by
  obtain ⟨p, hp, hpe⟩ := exists_linePoly_through L g hdeg (x + b • direction z) y
  refine ⟨p, hp, fun a => ?_⟩
  rw [hpe a, planeColReadback, planePoint_eq_linePoint_col]

omit [Fintype F] [DecidableEq F] in
/-- Every row of the row readbacks is a polynomial of degree `≤ d` in the second plane
coordinate. -/
theorem exists_planeRowSlicePoly (L : LineSystem direction) (g : L.Line → Polynomial F) {d : ℕ}
    (hdeg : ∀ ℓ, (g ℓ).natDegree ≤ d) (x : Fin m → F) (y z : Y) (a : F) :
    ∃ p : Polynomial F, p.natDegree ≤ d ∧
      ∀ b : F, p.eval b = planeRowReadback L g x y z a b := by
  obtain ⟨p, hp, hpe⟩ := exists_linePoly_through L g hdeg (x + a • direction y) z
  refine ⟨p, hp, fun b => ?_⟩
  rw [hpe b, planeRowReadback, planePoint_eq_linePoint_row]

omit [DecidableEq F] in
/-- **Claim A.10 item (a) in plane language**: `B_z` along `ℓ_{x,y}` is exactly the disagreement
of the row readbacks with `f` on the plane's column `b = 0`. -/
theorem lineEventDensity_lineBadSet_row (L : LineSystem direction) (g : L.Line → Polynomial F)
    (f : (Fin m → F) → F) (x : Fin m → F) (y z : Y) :
    lineEventDensity (lineBadSet L g f z) x (direction y) =
      eventProb (fun a : F =>
        planeRowReadback L g x y z a 0 ≠ f (linePoint x (direction y) a)) := by
  rw [eventProb_eq_avg_propIndicator]
  refine Probability.avg_eq_of_const fun a => ?_
  rw [planeRowReadback_snd_zero]
  rfl

omit [DecidableEq F] in
/-- **Claim A.10 item (b) in plane language**: `B_y` along `ℓ_{x,z}` is exactly the disagreement
of the column readbacks with `f` on the plane's row `a = 0`. -/
theorem lineEventDensity_lineBadSet_col (L : LineSystem direction) (g : L.Line → Polynomial F)
    (f : (Fin m → F) → F) (x : Fin m → F) (y z : Y) :
    lineEventDensity (lineBadSet L g f y) x (direction z) =
      eventProb (fun b : F =>
        planeColReadback L g x y z 0 b ≠ f (linePoint x (direction z) b)) := by
  rw [eventProb_eq_avg_propIndicator]
  refine Probability.avg_eq_of_const fun b => ?_
  rw [planeColReadback_fst_zero]
  rfl

/-- **`Q`'s boundary column is close to `f` along `ℓ_{x,y}`** (GLRSW, proof of Lemma A.8:
"for at least `9/10 - 1/200 > 4/5` fraction of `i`'s we have `f(x+i·y₁) = R(i,0) = Q(i,0)`").

All but `5/288` of the rows of `Q` agree with the row readbacks identically
(`eventProb_badRow_le`), and item (a) says the row readbacks agree with `f` on the column `b = 0`
outside a `1/200` fraction. -/
theorem eventProb_sliceFst_ne_f_le {d : ℕ} (hd : 5 * d ≤ Fintype.card F)
    (L : LineSystem direction) (g : L.Line → Polynomial F) (f : (Fin m → F) → F)
    (hdeg : ∀ ℓ, (g ℓ).natDegree ≤ d) (x : Fin m → F) (y z : Y)
    (Q : MvPolynomial (Fin 2) F) (hQ₁ : MvPolynomial.degreeOf 1 Q ≤ d)
    (hQdis : eventProb (fun p : F × F =>
      planeRowReadback L g x y z p.1 p.2 ≠ MvPolynomial.eval ![p.1, p.2] Q) ≤ 1 / 72)
    (ha : lineEventDensity (lineBadSet L g f z) x (direction y) ≤ 1 / 200) :
    eventProb (fun a : F =>
        MvPolynomial.eval ![a, (0 : F)] Q ≠ f (linePoint x (direction y) a)) ≤
      5 / 288 + 1 / 200 := by
  classical
  have hbad := eventProb_badRow_le hd (planeRowReadback L g x y z) Q hQ₁
    (exists_planeRowSlicePoly L g hdeg x y z) hQdis
  rw [lineEventDensity_lineBadSet_row] at ha
  have hmono : eventProb (fun a : F =>
      MvPolynomial.eval ![a, (0 : F)] Q ≠ f (linePoint x (direction y) a)) ≤
      eventProb (fun a : F =>
        (¬ ∀ b : F, planeRowReadback L g x y z a b = MvPolynomial.eval ![a, b] Q) ∨
          planeRowReadback L g x y z a 0 ≠ f (linePoint x (direction y) a)) := by
    refine eventProb_mono fun a hne => ?_
    by_cases hg : ∀ b : F, planeRowReadback L g x y z a b = MvPolynomial.eval ![a, b] Q
    · exact Or.inr (by rw [hg 0]; exact hne)
    · exact Or.inl hg
  have hor := Probability.eventProb_or_le
    (fun a : F => ¬ ∀ b : F, planeRowReadback L g x y z a b = MvPolynomial.eval ![a, b] Q)
    (fun a : F => planeRowReadback L g x y z a 0 ≠ f (linePoint x (direction y) a))
  linarith

/-- **`Q`'s boundary row is close to `f` along `ℓ_{x,z}`** — the mirror image of
`eventProb_sliceFst_ne_f_le`, from item (b) and `eventProb_badColumn_le`. -/
theorem eventProb_sliceSnd_ne_f_le {d : ℕ} (hd : 5 * d ≤ Fintype.card F)
    (L : LineSystem direction) (g : L.Line → Polynomial F) (f : (Fin m → F) → F)
    (hdeg : ∀ ℓ, (g ℓ).natDegree ≤ d) (x : Fin m → F) (y z : Y)
    (Q : MvPolynomial (Fin 2) F) (hQ₀ : MvPolynomial.degreeOf 0 Q ≤ d)
    (hQdis : eventProb (fun p : F × F =>
      planeColReadback L g x y z p.1 p.2 ≠ MvPolynomial.eval ![p.1, p.2] Q) ≤ 1 / 72)
    (hb : lineEventDensity (lineBadSet L g f y) x (direction z) ≤ 1 / 200) :
    eventProb (fun b : F =>
        MvPolynomial.eval ![(0 : F), b] Q ≠ f (linePoint x (direction z) b)) ≤
      5 / 288 + 1 / 200 := by
  classical
  have hbad := eventProb_badColumn_le hd (planeColReadback L g x y z) Q hQ₀
    (exists_planeColSlicePoly L g hdeg x y z) hQdis
  rw [lineEventDensity_lineBadSet_col] at hb
  have hmono : eventProb (fun b : F =>
      MvPolynomial.eval ![(0 : F), b] Q ≠ f (linePoint x (direction z) b)) ≤
      eventProb (fun b : F =>
        (¬ ∀ a : F, planeColReadback L g x y z a b = MvPolynomial.eval ![a, b] Q) ∨
          planeColReadback L g x y z 0 b ≠ f (linePoint x (direction z) b)) := by
    refine eventProb_mono fun b hne => ?_
    by_cases hg : ∀ a : F, planeColReadback L g x y z a b = MvPolynomial.eval ![a, b] Q
    · exact Or.inr (by rw [hg 0]; exact hne)
    · exact Or.inl hg
  have hor := Probability.eventProb_or_le
    (fun b : F => ¬ ∀ a : F, planeColReadback L g x y z a b = MvPolynomial.eval ![a, b] Q)
    (fun b : F => planeColReadback L g x y z 0 b ≠ f (linePoint x (direction z) b))
  linarith

/-- **`g` is the closest-polynomial oracle for `f`** — the *definition* of `f_𝕃` in BSVW and in
GLRSW ("`f_𝕃` is the restriction of `f` on each line of its closest degree-`d` polynomial").

This is a property of the *input* oracle, in exactly the sense that `IsCanonicalLineSystem` is a
property of the input line system; it is stated as a separate predicate on `LineSystem` (defined
in the module `PCP.BSVW03.LowDegree.Test`).

It is **not** an optional decoration: without it GLRSW's punchline (13) is *false*.
Counterexample: take `f = 0` and `g = 0` on every line except one line `ℓ₀ = ℓ_{x, y}`, where
`g ℓ₀ = 1`.  Then all four items of `claimA10Good` hold at `(x; y, z)` for any `z` (each of the
four densities is `0` or `1/|𝔽|`), yet the two origin readbacks are `1` and `0`.  GLRSW use
closest-ness in the proof of Lemma A.8 ("`Q(·,0)` is the closest degree-`d` polynomial of
`f|_{ℓ_{x,y₁}}`"). -/
def IsClosestPolynomialOracle (L : LineSystem direction) (g : L.Line → Polynomial F)
    (f : (Fin m → F) → F) (d : ℕ) : Prop :=
  ∀ (ℓ : L.Line) (p : Polynomial F), p.natDegree ≤ d →
    eventProb (fun t : F => (g ℓ).eval t ≠ f (L.point ℓ t)) ≤
      eventProb (fun t : F => p.eval t ≠ f (L.point ℓ t))

omit [Fintype F] [DecidableEq F] in
/-- **Reparametrizing a polynomial along an invertible affine change of variable.**  Precomposing
with an affine map does not raise the degree. -/
theorem exists_comp_affine {d : ℕ} {p : Polynomial F} (hp : p.natDegree ≤ d) (c₀ c₁ : F)
    (hc₁ : c₁ ≠ 0) :
    ∃ q : Polynomial F, q.natDegree ≤ d ∧ ∀ t : F, q.eval (c₀ + t * c₁) = p.eval t := by
  refine ⟨p.comp (Polynomial.C (-c₀ * c₁⁻¹) + Polynomial.C c₁⁻¹ * Polynomial.X), ?_, ?_⟩
  · refine Polynomial.natDegree_comp_le.trans ?_
    have hq : (Polynomial.C (-c₀ * c₁⁻¹) + Polynomial.C c₁⁻¹ * Polynomial.X :
        Polynomial F).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans ?_
      have h1 : (Polynomial.C c₁⁻¹ * Polynomial.X : Polynomial F).natDegree ≤ 1 := by
        simpa using Polynomial.natDegree_C_mul_le c₁⁻¹ (Polynomial.X : Polynomial F)
      exact max_le (le_trans (Polynomial.natDegree_C _).le (by norm_num)) h1
    calc p.natDegree *
          (Polynomial.C (-c₀ * c₁⁻¹) + Polynomial.C c₁⁻¹ * Polynomial.X).natDegree
        ≤ d * 1 := Nat.mul_le_mul hp hq
      _ = d := by ring
  · intro t
    rw [Polynomial.eval_comp]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    congr 1
    field_simp
    ring

omit [Fintype F] [DecidableEq F] in
/-- **The plane coordinate is an invertible affine reparametrization of the canonical one.**

`t ↦ x + t·y` and the canonical parametrization of `ℓ_{x,y}` differ by the affine map
`t ↦ c₀ + t·c₁`, whose slope `c₁` is nonzero precisely because `direction y ≠ 0`. -/
theorem exists_lineCoordAffine (L : LineSystem direction) (x : Fin m → F) (y : Y)
    (hy : direction y ≠ 0) :
    ∃ c₀ c₁ : F, c₁ ≠ 0 ∧
      (∀ t : F, L.param (L.through x y) (linePoint x (direction y) t) = c₀ + t * c₁) ∧
      ∀ t : F, L.point (L.through x y) (c₀ + t * c₁) = linePoint x (direction y) t := by
  obtain ⟨c₀, c₁, hc⟩ := exists_param_affine L (L.through x y) x (direction y)
    (point_through_mem L x y)
  have hc' : ∀ t : F,
      L.param (L.through x y) (linePoint x (direction y) t) = c₀ + t * c₁ := hc
  have hpoint : ∀ t : F,
      L.point (L.through x y) (c₀ + t * c₁) = linePoint x (direction y) t := by
    intro t
    obtain ⟨s, hs⟩ := L.point_through x y t
    have hst : s = c₀ + t * c₁ := by
      rw [← hc' t, ← hs, L.param_point]
    rw [← hst, hs]
  refine ⟨c₀, c₁, ?_, hc', hpoint⟩
  intro hzero
  subst hzero
  have h0 := hpoint 0
  have h1 := hpoint 1
  simp only [mul_zero, add_zero] at h0 h1
  rw [h0] at h1
  apply hy
  simpa [linePoint, eq_comm] using h1

/-- **The closest-polynomial step of GLRSW's proof of Lemma A.8.**

If a degree-`≤ d` polynomial `p` agrees with `f` on more than a `4/5` fraction of the line
`ℓ_{x,y}` — read in the plane coordinate `t ↦ x + t·y` — then the oracle's own polynomial for that
line, being *at least as close* to `f`, also agrees with `f` on more than `4/5` of it; the two then
agree with each other on more than `3/5` of the line, and `3/5 > 1/5 ≥ d/|𝔽|`, so univariate
rigidity forces them to be equal.

`hclosest` is phrased in the line's canonical parameter (that is how `f_𝕃` is defined), while
`hclose` is phrased in the plane coordinate; `exists_lineCoordAffine` supplies the affine
dictionary, and `hy : direction y ≠ 0` is what makes it invertible.  (A zero direction would
collapse the plane coordinate to the single point `x`, and Claim A.10 would carry no information
about `ℓ_{x,y}` at all.) -/
theorem forall_lineReadback_eq_of_closest
    (L : LineSystem direction) (g : L.Line → Polynomial F) (f : (Fin m → F) → F) {d : ℕ}
    (hdeg : ∀ ℓ, (g ℓ).natDegree ≤ d) (hd : 5 * d ≤ Fintype.card F)
    (hclosest : IsClosestPolynomialOracle L g f d)
    (x : Fin m → F) (y : Y) (hy : direction y ≠ 0) {p : Polynomial F} (hp : p.natDegree ≤ d)
    (hclose : eventProb (fun t : F => p.eval t ≠ f (linePoint x (direction y) t)) ≤
      5 / 288 + 1 / 200) :
    ∀ t : F, lineReadback L g (L.through x y) (linePoint x (direction y) t) = p.eval t := by
  classical
  obtain ⟨c₀, c₁, hc₁, hparam, hpoint⟩ := exists_lineCoordAffine L x y hy
  obtain ⟨q, hq, hqe⟩ := exists_comp_affine hp c₀ c₁ hc₁
  -- the affine change of coordinate, as an equivalence of the sample space
  let e : F ≃ F :=
    { toFun := fun t => c₀ + t * c₁
      invFun := fun u => (u - c₀) * c₁⁻¹
      left_inv := by intro t; field_simp; ring
      right_inv := by intro u; field_simp; ring }
  -- the competitor `q` is exactly `p` read in the canonical parameter
  have hqEq : (fun t : F => q.eval (e t) ≠ f (L.point (L.through x y) (e t))) =
      fun t : F => p.eval t ≠ f (linePoint x (direction y) t) := by
    funext t
    show (q.eval (c₀ + t * c₁) ≠ f (L.point (L.through x y) (c₀ + t * c₁))) = _
    rw [hqe t, hpoint t]
  have hqclose : eventProb (fun u : F => q.eval u ≠ f (L.point (L.through x y) u)) ≤
      5 / 288 + 1 / 200 := by
    rw [← eventProb_equiv e (fun t : F => q.eval (e t) ≠ f (L.point (L.through x y) (e t)))
      (fun u : F => q.eval u ≠ f (L.point (L.through x y) u)) (fun _ => Iff.rfl), hqEq]
    exact hclose
  -- the oracle's polynomial is at least as close
  have hgclose : eventProb (fun u : F =>
      (g (L.through x y)).eval u ≠ f (L.point (L.through x y) u)) ≤ 5 / 288 + 1 / 200 :=
    (hclosest (L.through x y) q hq).trans hqclose
  -- read that back in the plane coordinate
  obtain ⟨r, hr, hre⟩ := exists_linePoly_through L g hdeg x y
  have hrEq : (fun t : F => (g (L.through x y)).eval (e t) ≠
      f (L.point (L.through x y) (e t))) =
      fun t : F => r.eval t ≠ f (linePoint x (direction y) t) := by
    funext t
    show ((g (L.through x y)).eval (c₀ + t * c₁) ≠
      f (L.point (L.through x y) (c₀ + t * c₁))) = _
    rw [hpoint t, hre t, lineReadback, hparam t]
  have hrclose : eventProb (fun t : F => r.eval t ≠ f (linePoint x (direction y) t)) ≤
      5 / 288 + 1 / 200 := by
    rw [← hrEq, eventProb_equiv e (fun t : F => (g (L.through x y)).eval (e t) ≠
      f (L.point (L.through x y) (e t)))
      (fun u : F => (g (L.through x y)).eval u ≠ f (L.point (L.through x y) u))
      (fun _ => Iff.rfl)]
    exact hgclose
  -- two degree-`≤ d` polynomials both `4/5`-close to `f` on the line coincide
  have hFpos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  have hdF : (d : ℝ) / (Fintype.card F : ℝ) ≤ 1 / 5 := by
    rw [div_le_div_iff₀ hFpos (by norm_num : (0 : ℝ) < 5)]
    have : (5 : ℝ) * (d : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hd
    linarith
  have hrp : r = p := by
    by_contra hne
    have hag := (eventProb_eval_eq_le_of_ne hr hp hne).trans hdF
    have hmono : eventProb (fun t : F => r.eval t ≠ p.eval t) ≤
        eventProb (fun t : F => r.eval t ≠ f (linePoint x (direction y) t) ∨
          p.eval t ≠ f (linePoint x (direction y) t)) := by
      refine eventProb_mono fun t ht => ?_
      by_contra hcon
      push Not at hcon
      exact ht (by rw [hcon.1, hcon.2])
    have hor := Probability.eventProb_or_le
      (fun t : F => r.eval t ≠ f (linePoint x (direction y) t))
      (fun t : F => p.eval t ≠ f (linePoint x (direction y) t))
    have hcomp : eventProb (fun t : F => r.eval t ≠ p.eval t) =
        1 - eventProb (fun t : F => r.eval t = p.eval t) :=
      Probability.eventProb_not_eq_one_sub _
    rw [hcomp] at hmono
    linarith
  intro t
  rw [← hre t, hrp]

/-- **The boundary step of GLRSW's proof of Lemma A.8.**

`Q` agrees with the column and row readbacks outside a `1/72` fraction of the plane; all but a
`5/288` fraction of columns (resp. rows) therefore agree *identically*
(`eventProb_badColumn_le`, `eventProb_badRow_le`), so with items (a), (b) the two boundary slices
of `Q` are within `5/288 + 1/200 < 1/5` of `f` along the corresponding lines
(`eventProb_sliceFst_ne_f_le`, `eventProb_sliceSnd_ne_f_le`).  Closest-ness of the oracle then
pins the two boundary readbacks to `Q` (`forall_lineReadback_eq_of_closest`). -/
theorem forall_boundary_eq_of_planeCommon
    (L : LineSystem direction) (g : L.Line → Polynomial F) (f : (Fin m → F) → F) {d : ℕ}
    (hdeg : ∀ ℓ, (g ℓ).natDegree ≤ d) (hd : 5 * d ≤ Fintype.card F)
    (hclosest : IsClosestPolynomialOracle L g f d)
    (x : Fin m → F) (y z : Y) (hy : direction y ≠ 0) (hz : direction z ≠ 0)
    (Q : MvPolynomial (Fin 2) F)
    (hQ₀ : MvPolynomial.degreeOf 0 Q ≤ d) (hQ₁ : MvPolynomial.degreeOf 1 Q ≤ d)
    (hQdis : eventProb (fun p : F × F =>
        planeColReadback L g x y z p.1 p.2 ≠ MvPolynomial.eval ![p.1, p.2] Q ∨
          planeRowReadback L g x y z p.1 p.2 ≠ MvPolynomial.eval ![p.1, p.2] Q) < 1 / 72)
    (ha : lineEventDensity (lineBadSet L g f z) x (direction y) ≤ 1 / 200)
    (hb : lineEventDensity (lineBadSet L g f y) x (direction z) ≤ 1 / 200) :
    (∀ a : F, planeColReadback L g x y z a 0 = MvPolynomial.eval ![a, 0] Q) ∧
      (∀ b : F, planeRowReadback L g x y z 0 b = MvPolynomial.eval ![0, b] Q) := by
  classical
  have hcolQ : eventProb (fun p : F × F =>
      planeColReadback L g x y z p.1 p.2 ≠ MvPolynomial.eval ![p.1, p.2] Q) ≤ 1 / 72 :=
    le_of_lt (lt_of_le_of_lt (eventProb_mono fun _ h => Or.inl h) hQdis)
  have hrowQ : eventProb (fun p : F × F =>
      planeRowReadback L g x y z p.1 p.2 ≠ MvPolynomial.eval ![p.1, p.2] Q) ≤ 1 / 72 :=
    le_of_lt (lt_of_le_of_lt (eventProb_mono fun _ h => Or.inr h) hQdis)
  have h1 := eventProb_sliceFst_ne_f_le hd L g f hdeg x y z Q hQ₁ hrowQ ha
  have h2 := eventProb_sliceSnd_ne_f_le hd L g f hdeg x y z Q hQ₀ hcolQ hb
  have hp1 : (sliceFst Q 0).natDegree ≤ d := (natDegree_sliceFst_le Q 0).trans hQ₀
  have hp2 : (sliceSnd Q 0).natDegree ≤ d := (natDegree_sliceSnd_le Q 0).trans hQ₁
  have hclose1 : eventProb (fun t : F =>
      (sliceFst Q 0).eval t ≠ f (linePoint x (direction y) t)) ≤ 5 / 288 + 1 / 200 := by
    simpa only [eval_sliceFst] using h1
  have hclose2 : eventProb (fun t : F =>
      (sliceSnd Q 0).eval t ≠ f (linePoint x (direction z) t)) ≤ 5 / 288 + 1 / 200 := by
    simpa only [eval_sliceSnd] using h2
  refine ⟨fun a => ?_, fun b => ?_⟩
  · rw [planeColReadback_snd_zero,
      forall_lineReadback_eq_of_closest L g f hdeg hd hclosest x y hy hp1 hclose1 a,
      eval_sliceFst]
  · rw [planeRowReadback_fst_zero,
      forall_lineReadback_eq_of_closest L g f hdeg hd hclosest x z hz hp2 hclose2 b,
      eval_sliceSnd]

end Boundary


/-! ## The main statement of item 3

Two random lines through a common origin, with directions from the good set `T'`, carry line
polynomials that agree at that origin except with probability `2⁴⁰·γ·(1/|𝔽| + λ)`
(GLRSW Claim A.10 and Lemma A.8; BSVW, proof sketch of Lemma 4.4). -/

section Main

variable [DecidableEq F] {m : ℕ} {Y : Type*} [Fintype Y] [Nonempty Y]
  {direction : Y → (Fin m → F)}

/-- **The conjunction of GLRSW Claim A.10 items (a)–(d)** at the plane `(x; y, z)`.

The thresholds differ from GLRSW's by constant factors.  Theirs are `1/200` for all four items,
with the plane items derived from a `1/300` bound on the `B̄`-density of a line; the
Polishchuk–Spielman step used here (`exists_planeCommonPolynomial`, whose `γ < 1/10` caps the
admissible plane disagreement at `1/100`) needs the plane items at `1/300` instead of `1/200`, so
the `B̄`-density threshold is tightened to `1/500`.  BSVW do not try to optimize constants, and
the union bound has ample room (see `eventProb_claimA10_failure_le`). -/
def claimA10Good (L : LineSystem direction) (g : L.Line → Polynomial F)
    (f : (Fin m → F) → F) (x : Fin m → F) (y z : Y) : Prop :=
  lineEventDensity (lineBadSet L g f z) x (direction y) ≤ 1 / 200 ∧
    lineEventDensity (lineBadSet L g f y) x (direction z) ≤ 1 / 200 ∧
    lineEventDensity (planeBadSet L g f z) x (direction y) ≤ 1 / 500 ∧
    lineEventDensity (planeBadSet L g f y) x (direction z) ≤ 1 / 500

/-- A subset carrying at least a quarter of a nonempty type is nonempty. -/
theorem nonempty_of_card_le_four_mul {T : Finset Y}
    (hcard : (Fintype.card Y : ℝ) ≤ 4 * (T.card : ℝ)) : T.Nonempty := by
  rcases Finset.eq_empty_or_nonempty T with rfl | hT
  · exfalso
    have hpos : (0 : ℝ) < (Fintype.card Y : ℝ) := by exact_mod_cast Fintype.card_pos
    simp only [Finset.card_empty, Nat.cast_zero, mul_zero] at hcard
    linarith
  · exact hT

/-- **GLRSW Claim A.10**, specialized to
`t = 1`: all four items hold except with probability `2⁴⁰·γ·(1/|𝔽| + λ)`.

The four failure events are bounded by `eventProb_triple_last_le` / `eventProb_triple_mid_le`
(Sampling Lemma, restriction from `Y` to `T'`, and averaging over the fixed direction) at
parameters `(μ, ε, τ) = (γ, 1/400, 1/200)` for items (a), (b) and `(2¹⁰·γ, 1/1000, 1/500)` for
items (c), (d), the latter using `eventProb_planeBadSet_le` for the density of `B̄`.  The four
constants are `640000` twice and `4096000000` twice, summing to `8193280000 < 2⁴⁰`. -/
theorem eventProb_claimA10_failure_le
    (L : LineSystem direction) (hL : IsCanonicalLineSystem L) (g : L.Line → Polynomial F)
    (f : (Fin m → F) → F)
    {lambda γ : ℝ} (hbias : PCP.BGHSV04.finiteFieldSmallBias direction lambda)
    (hlambda : 0 ≤ lambda) (T' : Finset Y)
    (hcardT : (Fintype.card Y : ℝ) ≤ 4 * (T'.card : ℝ))
    (hgood : ∀ y ∈ T', eventProb (lineBadSet L g f y) ≤ γ)
    (hγ : 0 < γ) (hγle : γ ≤ 1 / 2 ^ 20) :
    eventProb (fun s : (Fin m → F) × {y : Y // y ∈ T'} × {y : Y // y ∈ T'} =>
        ¬ claimA10Good L g f s.1 s.2.1.1 s.2.2.1) ≤
      2 ^ 40 * γ * (1 / (Fintype.card F : ℝ) + lambda) := by
  classical
  have hFpos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  have hK : (0 : ℝ) ≤ 1 / (Fintype.card F : ℝ) + lambda := by positivity
  have hKγ : (0 : ℝ) ≤ (1 / (Fintype.card F : ℝ) + lambda) * γ := mul_nonneg hK hγ.le
  have hT : T'.Nonempty := nonempty_of_card_le_four_mul hcardT
  have hplane : ∀ w ∈ T', eventProb (planeBadSet L g f w) ≤ 1024 * γ := fun w hw =>
    (eventProb_planeBadSet_le L hL g f w).trans
      (by have := hgood w hw; linarith)
  -- items (a) and (b)
  have hA := eventProb_triple_last_le hT hcardT (fun w => lineBadSet L g f w) hbias hlambda
    hγ.le (by norm_num : (0:ℝ) < 1 / 400) (by linarith : γ + 1 / 400 ≤ (1 : ℝ) / 200) hgood
  have hB := eventProb_triple_mid_le hT hcardT (fun w => lineBadSet L g f w) hbias hlambda
    hγ.le (by norm_num : (0:ℝ) < 1 / 400) (by linarith : γ + 1 / 400 ≤ (1 : ℝ) / 200) hgood
  -- items (c) and (d)
  have hC := eventProb_triple_last_le hT hcardT (fun w => planeBadSet L g f w) hbias hlambda
    (by linarith : (0:ℝ) ≤ 1024 * γ) (by norm_num : (0:ℝ) < 1 / 1000)
    (by linarith : 1024 * γ + 1 / 1000 ≤ (1 : ℝ) / 500) hplane
  have hD := eventProb_triple_mid_le hT hcardT (fun w => planeBadSet L g f w) hbias hlambda
    (by linarith : (0:ℝ) ≤ 1024 * γ) (by norm_num : (0:ℝ) < 1 / 1000)
    (by linarith : 1024 * γ + 1 / 1000 ≤ (1 : ℝ) / 500) hplane
  -- the union bound
  have hsplit := Probability.eventProb_union3_le
    (Bad := fun s : (Fin m → F) × {y : Y // y ∈ T'} × {y : Y // y ∈ T'} =>
      ¬ claimA10Good L g f s.1 s.2.1.1 s.2.2.1)
    (A := fun s : (Fin m → F) × {y : Y // y ∈ T'} × {y : Y // y ∈ T'} =>
      ¬ lineEventDensity (lineBadSet L g f s.2.2.1) s.1 (direction s.2.1.1) ≤ 1 / 200)
    (B := fun s : (Fin m → F) × {y : Y // y ∈ T'} × {y : Y // y ∈ T'} =>
      ¬ lineEventDensity (lineBadSet L g f s.2.1.1) s.1 (direction s.2.2.1) ≤ 1 / 200)
    (C := fun s : (Fin m → F) × {y : Y // y ∈ T'} × {y : Y // y ∈ T'} =>
      ¬ lineEventDensity (planeBadSet L g f s.2.2.1) s.1 (direction s.2.1.1) ≤ 1 / 500 ∨
        ¬ lineEventDensity (planeBadSet L g f s.2.1.1) s.1 (direction s.2.2.1) ≤ 1 / 500)
    (by
      intro s hs
      unfold claimA10Good at hs
      by_cases h1 : lineEventDensity (lineBadSet L g f s.2.2.1) s.1 (direction s.2.1.1) ≤ 1 / 200
      · by_cases h2 : lineEventDensity (lineBadSet L g f s.2.1.1) s.1 (direction s.2.2.1) ≤ 1 / 200
        · refine Or.inr (Or.inr ?_)
          by_cases h3 : lineEventDensity (planeBadSet L g f s.2.2.1) s.1 (direction s.2.1.1) ≤
              1 / 500
          · exact Or.inr fun h4 => hs ⟨h1, h2, h3, h4⟩
          · exact Or.inl h3
        · exact Or.inr (Or.inl h2)
      · exact Or.inl h1)
  have hor := Probability.eventProb_or_le
    (fun s : (Fin m → F) × {y : Y // y ∈ T'} × {y : Y // y ∈ T'} =>
      ¬ lineEventDensity (planeBadSet L g f s.2.2.1) s.1 (direction s.2.1.1) ≤ 1 / 500)
    (fun s : (Fin m → F) × {y : Y // y ∈ T'} × {y : Y // y ∈ T'} =>
      ¬ lineEventDensity (planeBadSet L g f s.2.1.1) s.1 (direction s.2.2.1) ≤ 1 / 500)
  have e1 : 4 * ((1 / (Fintype.card F : ℝ) + lambda) * γ / (1 / 400 : ℝ) ^ (2 : ℕ)) =
      640000 * ((1 / (Fintype.card F : ℝ) + lambda) * γ) := by norm_num; ring
  have e2 : 4 * ((1 / (Fintype.card F : ℝ) + lambda) * (1024 * γ) / (1 / 1000 : ℝ) ^ (2 : ℕ)) =
      4096000000 * ((1 / (Fintype.card F : ℝ) + lambda) * γ) := by norm_num; ring
  rw [e1] at hA hB
  rw [e2] at hC hD
  have hfinal : (2 : ℝ) ^ 40 * γ * (1 / (Fintype.card F : ℝ) + lambda) =
      1099511627776 * ((1 / (Fintype.card F : ℝ) + lambda) * γ) := by norm_num; ring
  rw [hfinal]
  linarith

omit [Fintype Y] [Nonempty Y] in
/-- **GLRSW's (13)**: on the Claim A.10 good event the two line
polynomials through the common origin agree there.

The chain is: items (c), (d) give the plane row/column disagreement densities
(`planeRowDisagreementDensity_le_add`, `planeColDisagreementDensity_le_add`), which give
`Pr[R ≠ C] ≤ 1/150` (`eventProb_rowColDisagree_le_add`); Polishchuk–Spielman at `γ = 1/12`
(`exists_planeCommonPolynomial`, using `1/150 < 1/144 = (1/12)²`) produces the common
bidegree-`(d,d)` polynomial `Q`; the boundary step transfers the agreement to the two lines
through the origin; and `lineReadback_origin_eq_of_common` concludes. -/
theorem lineReadback_origin_eq_of_claimA10
    (L : LineSystem direction) (g : L.Line → Polynomial F) (f : (Fin m → F) → F) {d : ℕ}
    (hdeg : ∀ ℓ, (g ℓ).natDegree ≤ d) (hd : 5 * d ≤ Fintype.card F)
    (hclosest : IsClosestPolynomialOracle L g f d)
    (x : Fin m → F) (y z : Y) (hy : direction y ≠ 0) (hz : direction z ≠ 0)
    (hgd : claimA10Good L g f x y z) :
    lineReadback L g (L.through x y) x = lineReadback L g (L.through x z) x := by
  classical
  obtain ⟨ha, hb, hc, hdd⟩ := hgd
  have hrow : planeRowDisagreementDensity L g f x y z ≤ 1 / 300 :=
    (planeRowDisagreementDensity_le_add L g f x y z hc).trans (by norm_num)
  have hcol : planeColDisagreementDensity L g f x y z ≤ 1 / 300 :=
    (planeColDisagreementDensity_le_add L g f x y z hdd).trans (by norm_num)
  have hRC := eventProb_rowColDisagree_le_add L g f x y z hrow hcol
  obtain ⟨Q, hQ₀, hQ₁, hQdis⟩ := exists_planeCommonPolynomial L g hdeg x y z hd
    (γ := 1 / 12) (by norm_num) (by norm_num) (by nlinarith)
  obtain ⟨hcolQ, hrowQ⟩ := forall_boundary_eq_of_planeCommon L g f hdeg hd hclosest x y z hy hz Q
    hQ₀ hQ₁ (by nlinarith) ha hb
  have hcardpos : 0 < Fintype.card F := Fintype.card_pos
  have hdlt : d < (Finset.univ : Finset F).card := by
    rw [Finset.card_univ]; omega
  exact lineReadback_origin_eq_of_common L g hdeg x y z Q hQ₀ hQ₁ hdlt hdlt
    (fun a _ => hcolQ a) (fun b _ => hrowQ b)

/-- **BSVW Lemma 4.4, item 3's plane/bivariate core**, in the quantitative form of GLRSW's
Claim A.10 combined with (13), specialized to `t = 1`.

`T'` is the set of good directions: for `y ∈ T'`, `f` agrees with the `y`-line polynomial at all
but a `γ` fraction of points (GLRSW eq. (10); `γ` is BSVW's `δ'`).
The size hypothesis `|Y| ≤ 4·|T'|` is BSVW's `T' ⊆ T ⊆ S`, `|T| ≥ |S|/2`, `|T'| ≥ |T|/2`.

**Degree hypothesis: `5·d ≤ |𝔽|`, not the paper's `3·d ≤ |𝔽|`.**  The Polishchuk–Spielman step is
taken through the *packaged* theorem `PCP.BenSassonSudan.polishchukSpielman_bivariateTheorem`
(via `exists_planeCommonPolynomial`), whose threshold `2·(d/|A| + e/|B| + γ) < 1` costs the extra
factor; GLRSW instead use the two underlying PS lemmas, which keep `3·d ≤ |𝔽|`.  That sharper
argument is `exists_planeCommonPolynomial_of_three_mul`, but it returns a *structural*
conclusion (whole rows and columns on which `Q` equals the readback, `9/10` of each) rather than
the `2γ²` plane-disagreement bound that `eventProb_bad{Row,Column}_le` and the slice bounds below
use, and its `9/10` is weaker than the `1 - 5/288` those constants were tuned around.
The separate `eventProb_originDisagreement_le_of_three_mul` below proves the paper's `3·d` version
by retuning the boundary estimates for the structural conclusion.

**`hclosest` is required**: see `IsClosestPolynomialOracle` for the counterexample showing that
the four Claim A.10 items alone do not force the two origin readbacks to agree.

**`hdir` is required**: a direction `w` with `direction w = 0` collapses the plane coordinate
`t ↦ x + t·w` to the single point `x`, so Claim A.10 carries no information about `ℓ_{x,w}` at
all.  BSVW's `S` is a set of *directions of lines*, so this is a nondegeneracy convention, not a
restriction; it enters through `exists_lineCoordAffine`. -/
theorem eventProb_originDisagreement_le
    (L : LineSystem direction) (hL : IsCanonicalLineSystem L) (g : L.Line → Polynomial F)
    (f : (Fin m → F) → F) {d : ℕ} (hdeg : ∀ ℓ, (g ℓ).natDegree ≤ d)
    (hd : 5 * d ≤ Fintype.card F)
    (hclosest : IsClosestPolynomialOracle L g f d)
    {lambda γ : ℝ} (hbias : PCP.BGHSV04.finiteFieldSmallBias direction lambda)
    (hlambda : 0 ≤ lambda) (T' : Finset Y) (hdir : ∀ w ∈ T', direction w ≠ 0)
    (hcardT : (Fintype.card Y : ℝ) ≤ 4 * (T'.card : ℝ))
    (hgood : ∀ y ∈ T', eventProb (lineBadSet L g f y) ≤ γ)
    (hγ : 0 < γ) (hγle : γ ≤ 1 / 2 ^ 20) :
    eventProb (fun s : (Fin m → F) × {y : Y // y ∈ T'} × {y : Y // y ∈ T'} =>
        lineReadback L g (L.through s.1 s.2.1.1) s.1 ≠
          lineReadback L g (L.through s.1 s.2.2.1) s.1) ≤
      2 ^ 40 * γ * (1 / (Fintype.card F : ℝ) + lambda) := by
  refine le_trans (eventProb_mono fun s hs => ?_)
    (eventProb_claimA10_failure_le L hL g f hbias hlambda T' hcardT hgood hγ hγle)
  exact fun hgd => hs (lineReadback_origin_eq_of_claimA10 L g f hdeg hd hclosest
    s.1 s.2.1.1 s.2.2.1 (hdir _ s.2.1.2) (hdir _ s.2.2.2) hgd)

end Main

/-! ## The `3·d` argument for item 3

`exists_planeCommonPolynomial_of_three_mul` delivers *whole* rows and columns on which `Q` is
exactly the readback — at least a `9/10` fraction of each — where the packaged theorem delivers a
`2γ²` bound on the plane disagreement.  The structural form is strictly more usable, and it makes
`eventProb_bad{Row,Column}_le` unnecessary: the bad-row (bad-column) probability is read straight
off the `9/10` count.  The rest of the chain is the `5·d` chain with two constants retuned:

| step | `5·d` argument | `3·d` argument |
| --- | --- | --- |
| bad rows / columns of `Q` | `5/288 ≈ 0.0174` | `1/10` |
| boundary slice against `f` | `5/288 + 1/200 ≈ 0.0224` | `1/10 + 1/200 = 0.105` |
| rigidity margin `2θ + d/|𝔽| < 1` | `0.0447 + 1/5 ≈ 0.245` | `0.21 + 1/3 ≈ 0.543` |

so the sharper degree hypothesis costs a factor of about `6` in the boundary constant while the
rigidity margin still closes with more than `0.45` to spare.  Claim A.10 itself
(`eventProb_claimA10_failure_le`) mentions no degree and is reused verbatim; the plane
disagreement it feeds is `1/150`, comfortably under the `1/100` that
`exists_planeCommonPolynomial_of_three_mul` admits. -/

section ThreeMulBoundary

variable [DecidableEq F] {m : ℕ} {Y : Type*} {direction : Y → (Fin m → F)}

omit [DecidableEq F] in
/-- **A large agreement set bounds the failure probability.**  If `P` holds at every element of
`I ⊆ 𝔽` then `P` fails with probability at most `1 - |I|/|𝔽|`. -/
theorem eventProb_not_le_one_sub_card_div {P : F → Prop} {I : Finset F}
    (hI : ∀ a ∈ I, P a) :
    eventProb (fun a : F => ¬ P a) ≤ 1 - (I.card : ℝ) / (Fintype.card F : ℝ) := by
  classical
  have hIle : I.card ≤ Fintype.card F := by
    simpa [Finset.card_univ] using Finset.card_le_card (Finset.subset_univ I)
  have hmono : eventProb (fun a : F => ¬ P a) ≤
      eventProb (fun a : F => a ∈ (Finset.univ \ I : Finset F)) :=
    eventProb_mono fun a ha =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, fun h => ha (hI a h)⟩
  rw [Probability.eventProb_mem_finset, Finset.card_sdiff_of_subset (Finset.subset_univ I),
    Finset.card_univ] at hmono
  have hpos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
  have hcast : ((Fintype.card F - I.card : ℕ) : ℝ) = (Fintype.card F : ℝ) - (I.card : ℝ) :=
    Nat.cast_sub hIle
  rw [hcast, sub_div, div_self (ne_of_gt hpos)] at hmono
  exact hmono

omit [DecidableEq F] in
/-- **The `9/10` count, probabilistically.**  This is the `3·d` argument's replacement for
`eventProb_bad{Row,Column}_le`: the structural output of
`exists_planeCommonPolynomial_of_three_mul` already names a set of good rows (columns) of relative
size `≥ 9/10`, so the failure probability is at most `1/10` with no degree hypothesis at all. -/
theorem eventProb_not_le_one_div_ten_of_card_ge {P : F → Prop} {I : Finset F}
    (hI : ∀ a ∈ I, P a) (hcard : 9 * Fintype.card F ≤ 10 * I.card) :
    eventProb (fun a : F => ¬ P a) ≤ 1 / 10 := by
  have h := eventProb_not_le_one_sub_card_div hI
  have hpos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
  have hc : (9 : ℝ) * (Fintype.card F : ℝ) ≤ 10 * (I.card : ℝ) := by exact_mod_cast hcard
  have hratio : (9 : ℝ) / 10 ≤ (I.card : ℝ) / (Fintype.card F : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num : (0:ℝ) < 10) hpos]
    linarith
  linarith

/-- **`Q`'s boundary column is close to `f` along `ℓ_{x,y}`, from the structural output.**

The `3·d` analogue of `eventProb_sliceFst_ne_f_le`: all rows in `Irow` agree with `Q` identically,
and `Irow` covers at least `9/10` of `𝔽`, so the boundary column of `Q` differs from `f` on at
most `1/10 + 1/200` of the line.  No degree hypothesis is needed here — the `9/10` count has
already done the work that `eventProb_badRow_le` did in the `5·d` argument. -/
theorem eventProb_sliceFst_ne_f_le_of_mem
    (L : LineSystem direction) (g : L.Line → Polynomial F) (f : (Fin m → F) → F)
    (x : Fin m → F) (y z : Y) (Q : MvPolynomial (Fin 2) F)
    {Irow : Finset F} (hIrow : 9 * Fintype.card F ≤ 10 * Irow.card)
    (hrowQ : ∀ a ∈ Irow, ∀ b : F, planeRowReadback L g x y z a b = MvPolynomial.eval ![a, b] Q)
    (ha : lineEventDensity (lineBadSet L g f z) x (direction y) ≤ 1 / 200) :
    eventProb (fun a : F =>
        MvPolynomial.eval ![a, (0 : F)] Q ≠ f (linePoint x (direction y) a)) ≤
      1 / 10 + 1 / 200 := by
  classical
  have hbad : eventProb (fun a : F =>
      ¬ ∀ b : F, planeRowReadback L g x y z a b = MvPolynomial.eval ![a, b] Q) ≤ 1 / 10 :=
    eventProb_not_le_one_div_ten_of_card_ge hrowQ hIrow
  rw [lineEventDensity_lineBadSet_row] at ha
  have hmono : eventProb (fun a : F =>
      MvPolynomial.eval ![a, (0 : F)] Q ≠ f (linePoint x (direction y) a)) ≤
      eventProb (fun a : F =>
        (¬ ∀ b : F, planeRowReadback L g x y z a b = MvPolynomial.eval ![a, b] Q) ∨
          planeRowReadback L g x y z a 0 ≠ f (linePoint x (direction y) a)) := by
    refine eventProb_mono fun a hne => ?_
    by_cases hg : ∀ b : F, planeRowReadback L g x y z a b = MvPolynomial.eval ![a, b] Q
    · exact Or.inr (by rw [hg 0]; exact hne)
    · exact Or.inl hg
  have hor := Probability.eventProb_or_le
    (fun a : F => ¬ ∀ b : F, planeRowReadback L g x y z a b = MvPolynomial.eval ![a, b] Q)
    (fun a : F => planeRowReadback L g x y z a 0 ≠ f (linePoint x (direction y) a))
  linarith

/-- **`Q`'s boundary row is close to `f` along `ℓ_{x,z}`** — the mirror image of
`eventProb_sliceFst_ne_f_le_of_mem`, from item (b) and the `9/10` column count. -/
theorem eventProb_sliceSnd_ne_f_le_of_mem
    (L : LineSystem direction) (g : L.Line → Polynomial F) (f : (Fin m → F) → F)
    (x : Fin m → F) (y z : Y) (Q : MvPolynomial (Fin 2) F)
    {Icol : Finset F} (hIcol : 9 * Fintype.card F ≤ 10 * Icol.card)
    (hcolQ : ∀ b ∈ Icol, ∀ a : F, planeColReadback L g x y z a b = MvPolynomial.eval ![a, b] Q)
    (hb : lineEventDensity (lineBadSet L g f y) x (direction z) ≤ 1 / 200) :
    eventProb (fun b : F =>
        MvPolynomial.eval ![(0 : F), b] Q ≠ f (linePoint x (direction z) b)) ≤
      1 / 10 + 1 / 200 := by
  classical
  have hbad : eventProb (fun b : F =>
      ¬ ∀ a : F, planeColReadback L g x y z a b = MvPolynomial.eval ![a, b] Q) ≤ 1 / 10 :=
    eventProb_not_le_one_div_ten_of_card_ge hcolQ hIcol
  rw [lineEventDensity_lineBadSet_col] at hb
  have hmono : eventProb (fun b : F =>
      MvPolynomial.eval ![(0 : F), b] Q ≠ f (linePoint x (direction z) b)) ≤
      eventProb (fun b : F =>
        (¬ ∀ a : F, planeColReadback L g x y z a b = MvPolynomial.eval ![a, b] Q) ∨
          planeColReadback L g x y z 0 b ≠ f (linePoint x (direction z) b)) := by
    refine eventProb_mono fun b hne => ?_
    by_cases hg : ∀ a : F, planeColReadback L g x y z a b = MvPolynomial.eval ![a, b] Q
    · exact Or.inr (by rw [hg 0]; exact hne)
    · exact Or.inl hg
  have hor := Probability.eventProb_or_le
    (fun b : F => ¬ ∀ a : F, planeColReadback L g x y z a b = MvPolynomial.eval ![a, b] Q)
    (fun b : F => planeColReadback L g x y z 0 b ≠ f (linePoint x (direction z) b))
  linarith

/-- **Closest-ness pins the line readback, with the rigidity margin left free.**

This is `forall_lineReadback_eq_of_closest` with its two numeric inputs — the closeness `θ` of the
competitor `p` to `f` along the line, and the degree ratio `d/|𝔽|` — exposed as a single
hypothesis `2·θ + d/|𝔽| < 1`.  The `5·d` argument instantiates it at `θ = 5/288 + 1/200`,
`d/|𝔽| ≤ 1/5`; the `3·d` argument at `θ = 1/10 + 1/200`, `d/|𝔽| ≤ 1/3`. -/
theorem forall_lineReadback_eq_of_closest_of_margin
    (L : LineSystem direction) (g : L.Line → Polynomial F) (f : (Fin m → F) → F) {d : ℕ}
    (hdeg : ∀ ℓ, (g ℓ).natDegree ≤ d)
    (hclosest : IsClosestPolynomialOracle L g f d)
    (x : Fin m → F) (y : Y) (hy : direction y ≠ 0) {p : Polynomial F} (hp : p.natDegree ≤ d)
    {θ : ℝ} (hmargin : 2 * θ + (d : ℝ) / (Fintype.card F : ℝ) < 1)
    (hclose : eventProb (fun t : F => p.eval t ≠ f (linePoint x (direction y) t)) ≤ θ) :
    ∀ t : F, lineReadback L g (L.through x y) (linePoint x (direction y) t) = p.eval t := by
  classical
  obtain ⟨c₀, c₁, hc₁, hparam, hpoint⟩ := exists_lineCoordAffine L x y hy
  obtain ⟨q, hq, hqe⟩ := exists_comp_affine hp c₀ c₁ hc₁
  let e : F ≃ F :=
    { toFun := fun t => c₀ + t * c₁
      invFun := fun u => (u - c₀) * c₁⁻¹
      left_inv := by intro t; field_simp; ring
      right_inv := by intro u; field_simp; ring }
  have hqEq : (fun t : F => q.eval (e t) ≠ f (L.point (L.through x y) (e t))) =
      fun t : F => p.eval t ≠ f (linePoint x (direction y) t) := by
    funext t
    show (q.eval (c₀ + t * c₁) ≠ f (L.point (L.through x y) (c₀ + t * c₁))) = _
    rw [hqe t, hpoint t]
  have hqclose : eventProb (fun u : F => q.eval u ≠ f (L.point (L.through x y) u)) ≤ θ := by
    rw [← eventProb_equiv e (fun t : F => q.eval (e t) ≠ f (L.point (L.through x y) (e t)))
      (fun u : F => q.eval u ≠ f (L.point (L.through x y) u)) (fun _ => Iff.rfl), hqEq]
    exact hclose
  have hgclose : eventProb (fun u : F =>
      (g (L.through x y)).eval u ≠ f (L.point (L.through x y) u)) ≤ θ :=
    (hclosest (L.through x y) q hq).trans hqclose
  obtain ⟨r, hr, hre⟩ := exists_linePoly_through L g hdeg x y
  have hrEq : (fun t : F => (g (L.through x y)).eval (e t) ≠
      f (L.point (L.through x y) (e t))) =
      fun t : F => r.eval t ≠ f (linePoint x (direction y) t) := by
    funext t
    show ((g (L.through x y)).eval (c₀ + t * c₁) ≠
      f (L.point (L.through x y) (c₀ + t * c₁))) = _
    rw [hpoint t, hre t, lineReadback, hparam t]
  have hrclose : eventProb (fun t : F => r.eval t ≠ f (linePoint x (direction y) t)) ≤ θ := by
    rw [← hrEq, eventProb_equiv e (fun t : F => (g (L.through x y)).eval (e t) ≠
      f (L.point (L.through x y) (e t)))
      (fun u : F => (g (L.through x y)).eval u ≠ f (L.point (L.through x y) u))
      (fun _ => Iff.rfl)]
    exact hgclose
  have hrp : r = p := by
    by_contra hne
    have hag := eventProb_eval_eq_le_of_ne hr hp hne
    have hmono : eventProb (fun t : F => r.eval t ≠ p.eval t) ≤
        eventProb (fun t : F => r.eval t ≠ f (linePoint x (direction y) t) ∨
          p.eval t ≠ f (linePoint x (direction y) t)) := by
      refine eventProb_mono fun t ht => ?_
      by_contra hcon
      push Not at hcon
      exact ht (by rw [hcon.1, hcon.2])
    have hor := Probability.eventProb_or_le
      (fun t : F => r.eval t ≠ f (linePoint x (direction y) t))
      (fun t : F => p.eval t ≠ f (linePoint x (direction y) t))
    have hcomp : eventProb (fun t : F => r.eval t ≠ p.eval t) =
        1 - eventProb (fun t : F => r.eval t = p.eval t) :=
      Probability.eventProb_not_eq_one_sub _
    rw [hcomp] at hmono
    linarith
  intro t
  rw [← hre t, hrp]

omit [DecidableEq F] in
/-- The rigidity margin at `3·d ≤ |𝔽|` and `θ = 1/10 + 1/200`: `0.21 + 1/3 < 1`. -/
theorem rigidity_margin_of_three_mul {d : ℕ} (hd : 3 * d ≤ Fintype.card F) :
    2 * (1 / 10 + 1 / 200 : ℝ) + (d : ℝ) / (Fintype.card F : ℝ) < 1 := by
  have hpos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
  have hd' : (3 : ℝ) * (d : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hd
  have hdF : (d : ℝ) / (Fintype.card F : ℝ) ≤ 1 / 3 := by
    rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 3)]
    linarith
  linarith

/-- **The boundary step of GLRSW's proof of Lemma A.8, at `3·d ≤ |𝔽|`.**

The `3·d` analogue of `forall_boundary_eq_of_planeCommon`.  Its input is the *structural* output of
`exists_planeCommonPolynomial_of_three_mul` — sets `Irow`, `Icol` of relative size `≥ 9/10` on
whose rows (columns) `Q` is exactly the readback — rather than a plane-disagreement bound.  The two
boundary slices of `Q` are then within `1/10 + 1/200` of `f`, and closest-ness pins the boundary
readbacks to `Q` through `forall_lineReadback_eq_of_closest_of_margin`. -/
theorem forall_boundary_eq_of_planeCommon_of_three_mul
    (L : LineSystem direction) (g : L.Line → Polynomial F) (f : (Fin m → F) → F) {d : ℕ}
    (hdeg : ∀ ℓ, (g ℓ).natDegree ≤ d) (hd : 3 * d ≤ Fintype.card F)
    (hclosest : IsClosestPolynomialOracle L g f d)
    (x : Fin m → F) (y z : Y) (hy : direction y ≠ 0) (hz : direction z ≠ 0)
    (Q : MvPolynomial (Fin 2) F)
    (hQ₀ : MvPolynomial.degreeOf 0 Q ≤ d) (hQ₁ : MvPolynomial.degreeOf 1 Q ≤ d)
    {Irow Icol : Finset F}
    (hIrow : 9 * Fintype.card F ≤ 10 * Irow.card)
    (hIcol : 9 * Fintype.card F ≤ 10 * Icol.card)
    (hrowQ : ∀ a ∈ Irow, ∀ b : F, planeRowReadback L g x y z a b = MvPolynomial.eval ![a, b] Q)
    (hcolQ : ∀ b ∈ Icol, ∀ a : F, planeColReadback L g x y z a b = MvPolynomial.eval ![a, b] Q)
    (ha : lineEventDensity (lineBadSet L g f z) x (direction y) ≤ 1 / 200)
    (hb : lineEventDensity (lineBadSet L g f y) x (direction z) ≤ 1 / 200) :
    (∀ a : F, planeColReadback L g x y z a 0 = MvPolynomial.eval ![a, 0] Q) ∧
      (∀ b : F, planeRowReadback L g x y z 0 b = MvPolynomial.eval ![0, b] Q) := by
  classical
  have h1 := eventProb_sliceFst_ne_f_le_of_mem L g f x y z Q hIrow hrowQ ha
  have h2 := eventProb_sliceSnd_ne_f_le_of_mem L g f x y z Q hIcol hcolQ hb
  have hp1 : (sliceFst Q 0).natDegree ≤ d := (natDegree_sliceFst_le Q 0).trans hQ₀
  have hp2 : (sliceSnd Q 0).natDegree ≤ d := (natDegree_sliceSnd_le Q 0).trans hQ₁
  have hclose1 : eventProb (fun t : F =>
      (sliceFst Q 0).eval t ≠ f (linePoint x (direction y) t)) ≤ 1 / 10 + 1 / 200 := by
    simpa only [eval_sliceFst] using h1
  have hclose2 : eventProb (fun t : F =>
      (sliceSnd Q 0).eval t ≠ f (linePoint x (direction z) t)) ≤ 1 / 10 + 1 / 200 := by
    simpa only [eval_sliceSnd] using h2
  have hmargin := rigidity_margin_of_three_mul (F := F) hd
  refine ⟨fun a => ?_, fun b => ?_⟩
  · rw [planeColReadback_snd_zero,
      forall_lineReadback_eq_of_closest_of_margin L g f hdeg hclosest x y hy hp1 hmargin
        hclose1 a, eval_sliceFst]
  · rw [planeRowReadback_fst_zero,
      forall_lineReadback_eq_of_closest_of_margin L g f hdeg hclosest x z hz hp2 hmargin
        hclose2 b, eval_sliceSnd]

end ThreeMulBoundary

section MainThreeMul

variable [DecidableEq F] {m : ℕ} {Y : Type*} [Fintype Y] [Nonempty Y]
  {direction : Y → (Fin m → F)}

omit [Fintype Y] [Nonempty Y] in
/-- **(13) at `3·d ≤ |𝔽|`**: the `3·d` analogue of `lineReadback_origin_eq_of_claimA10`.

The chain is the same except at the Polishchuk–Spielman step: items (c), (d) give
`Pr[R ≠ C] ≤ 1/150`, which is below the `1/100` that `exists_planeCommonPolynomial_of_three_mul`
admits (its locator runs at `γ = psSharpGamma F > 1/10`, so `1/100 < γ²`).  That returns `Q`
together with the `9/10`-dense sets of rows and columns on which it *is* the readback, and
`forall_boundary_eq_of_planeCommon_of_three_mul` finishes as before. -/
theorem lineReadback_origin_eq_of_claimA10_of_three_mul
    (L : LineSystem direction) (g : L.Line → Polynomial F) (f : (Fin m → F) → F) {d : ℕ}
    (hdeg : ∀ ℓ, (g ℓ).natDegree ≤ d) (hd : 3 * d ≤ Fintype.card F)
    (hclosest : IsClosestPolynomialOracle L g f d)
    (x : Fin m → F) (y z : Y) (hy : direction y ≠ 0) (hz : direction z ≠ 0)
    (hgd : claimA10Good L g f x y z) :
    lineReadback L g (L.through x y) x = lineReadback L g (L.through x z) x := by
  classical
  obtain ⟨ha, hb, hc, hdd⟩ := hgd
  have hrow : planeRowDisagreementDensity L g f x y z ≤ 1 / 300 :=
    (planeRowDisagreementDensity_le_add L g f x y z hc).trans (by norm_num)
  have hcol : planeColDisagreementDensity L g f x y z ≤ 1 / 300 :=
    (planeColDisagreementDensity_le_add L g f x y z hdd).trans (by norm_num)
  have hRC := eventProb_rowColDisagree_le_add L g f x y z hrow hcol
  obtain ⟨Q, Irow, Icol, hQ₀, hQ₁, hIrow, hIcol, hrowQ, hcolQ⟩ :=
    exists_planeCommonPolynomial_of_three_mul L g hdeg x y z hd (by linarith)
  obtain ⟨hcol0, hrow0⟩ := forall_boundary_eq_of_planeCommon_of_three_mul L g f hdeg hd hclosest
    x y z hy hz Q hQ₀ hQ₁ hIrow hIcol hrowQ hcolQ ha hb
  have hcardpos : 0 < Fintype.card F := Fintype.card_pos
  have hdlt : d < (Finset.univ : Finset F).card := by
    rw [Finset.card_univ]; omega
  exact lineReadback_origin_eq_of_common L g hdeg x y z Q hQ₀ hQ₁ hdlt hdlt
    (fun a _ => hcol0 a) (fun b _ => hrow0 b)

/-- **BSVW Lemma 4.4, item 3's plane/bivariate core, at the paper's own degree bound
`3·d ≤ |𝔽|`.**

Statement and conclusion are those of `eventProb_originDisagreement_le`; only the degree hypothesis
changes, from `5·d ≤ |𝔽|` to BSVW's literal `3·d ≤ |𝔽|`.  The Polishchuk–Spielman step is taken
through `exists_planeCommonPolynomial_of_three_mul` (the two underlying PS lemmas, as GLRSW do)
instead of the packaged bivariate theorem, and the two constants this retunes are the
bad-row/bad-column fraction (`1/10` where the `5·d` chain had `5/288`) and hence the boundary
closeness (`1/10 + 1/200` where it had `5/288 + 1/200`); the rigidity margin
`2·(1/10 + 1/200) + 1/3 ≈ 0.543 < 1` still closes with room to spare
(`rigidity_margin_of_three_mul`).  Claim A.10 mentions no degree, so
`eventProb_claimA10_failure_le` is reused unchanged, and the failure bound is identical. -/
theorem eventProb_originDisagreement_le_of_three_mul
    (L : LineSystem direction) (hL : IsCanonicalLineSystem L) (g : L.Line → Polynomial F)
    (f : (Fin m → F) → F) {d : ℕ} (hdeg : ∀ ℓ, (g ℓ).natDegree ≤ d)
    (hd : 3 * d ≤ Fintype.card F)
    (hclosest : IsClosestPolynomialOracle L g f d)
    {lambda γ : ℝ} (hbias : PCP.BGHSV04.finiteFieldSmallBias direction lambda)
    (hlambda : 0 ≤ lambda) (T' : Finset Y) (hdir : ∀ w ∈ T', direction w ≠ 0)
    (hcardT : (Fintype.card Y : ℝ) ≤ 4 * (T'.card : ℝ))
    (hgood : ∀ y ∈ T', eventProb (lineBadSet L g f y) ≤ γ)
    (hγ : 0 < γ) (hγle : γ ≤ 1 / 2 ^ 20) :
    eventProb (fun s : (Fin m → F) × {y : Y // y ∈ T'} × {y : Y // y ∈ T'} =>
        lineReadback L g (L.through s.1 s.2.1.1) s.1 ≠
          lineReadback L g (L.through s.1 s.2.2.1) s.1) ≤
      2 ^ 40 * γ * (1 / (Fintype.card F : ℝ) + lambda) := by
  refine le_trans (eventProb_mono fun s hs => ?_)
    (eventProb_claimA10_failure_le L hL g f hbias hlambda T' hcardT hgood hγ hγle)
  exact fun hgd => hs (lineReadback_origin_eq_of_claimA10_of_three_mul L g f hdeg hd hclosest
    s.1 s.2.1.1 s.2.2.1 (hdir _ s.2.1.2) (hdir _ s.2.2.2) hgd)

end MainThreeMul

end

end
end PCP.BSVW03
