import PCP.MRLowDegree.Section7.Hyperplane.Geometry
import PCP.MRLowDegree.Section8.Relation
import PCP.Polynomial.RootUniqueness

/-!
# Cross-family line Schwartz–Zippel in Lemma 7.3

This file formalises the *cross-family* line argument in the proof of Lemma 7.3 of
Moshkovitz–Raz, *Sub-constant error low degree test of almost-linear size*:

> "For every line of the form `l = affine(Σ aᵢ yᵢ ; y_k) ⊆ s'ⱼ`, the polynomial
> `Q|l` has degree at most `d`.  Moreover, for every `0 ≤ i ≤ d`, `Q|l` and
> `A(s'ⱼ)` identify on `l ∩ sᵢ`.  By the Schwartz–Zippel lemma, `Q|l` and
> `A(s'ⱼ)` identify on the entire line `l`.  Thus, for every `0 ≤ j ≤ 2d`,
> `Q` and `A` identify on `s'ⱼ`."

Each vertex `s'ⱼ` is a represented hyperplane; its `carrier` is the set of ambient points of
the codimension-one flat.  The paper's conclusion `(Q ≡ A)(s'ⱼ)` is agreement on this carrier,
not on the whole ambient space.  In our encoding it is
`plowDimFixedCoreSection8PairExplains localPolynomial Q s'ⱼ`
(module `PCP.MRLowDegree.DimensionInduction.HyperplaneRestriction`).

## Encoding of the line argument

The carrier of `s'ⱼ` is parameterised by chart coordinates `x : Fin k → F`
through `point_{s'ⱼ} : (Fin k → F) → ManifoldAmbient F (k+1)`.  The difference of the
candidate `Q` and the local decoder on this carrier is

  `D := localPolynomial s'ⱼ − pullback_{s'ⱼ} Q : MvPolynomial (Fin k) F`,

whose evaluation at a chart point `x` is `eval x (localPolynomial s'ⱼ) −
eval (point_{s'ⱼ} x) Q` (`eval_plowDimRepresentedHyperplanePullbackPolynomial`).
A `y_k`-line inside `s'ⱼ` is the family obtained by varying one chart coordinate
`c : Fin k` (the `y_k`-direction in `s'ⱼ`'s chart) while pinning the rest.

The cross-family step is then the following univariate Schwartz–Zippel propagation, stated
for `D`:

* per line (`mvPolynomial_zero_on_coordinateLine_of_natDegree_le`): if the
  restriction of `D` to the coordinate-`c` line through a base point has
  univariate degree `≤ d` (the paper's "`Q|l` has degree ≤ d") and vanishes at
  `> d` distinct values (the `d+1` intersection points `l ∩ sᵢ`), then it
  vanishes on the whole line;
* over all lines (`mvPolynomial_eval_eq_zero_of_coordinateLine_vanishing`): if
  this holds for every base point with a fixed node set, `D` vanishes at
  every chart point, i.e. `Q` and the local decoder agree on the whole carrier.
  The conclusion is pointwise vanishing rather than `D = 0`: over a finite field a
  nonzero polynomial can vanish everywhere, and pointwise agreement is what
  `(Q ≡ A)(s')` asserts.

`eval_eq_eval_point_of_pairExplains_of_consistent` derives one node agreement from
interpolation on `sᵢ` and clique consistency, and
`plowDimFixedCoreSection8PairExplains_of_coordinateLine_agreement` states the result as the
paper's conclusion `(Q ≡ A)(s'ⱼ)`.  Its hypotheses are the along-line degree bound and the
`d+1` node agreements; the frame selection and the construction of `Q` are not part of this
file.
-/

namespace PCP.MRLowDegree
section

open DHK

noncomputable section

open scoped BigOperators
open PCP.MRLowDegree.ReedMuller

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {k : ℕ}

/-! ## Coordinate-line restriction of a `Fin k`-variable polynomial

We restrict an ambient chart polynomial `D : MvPolynomial (Fin k) F` to the line
obtained by varying a single coordinate `c : Fin k` while pinning all others to a
base point `b`.  This is the abstract `y_k`-line of Lemma 7.3. -/

/-- Coordinate substitution for the line varying coordinate `c` through base `b`:
coordinate `c` becomes the univariate variable `X`, every other coordinate is the
constant `b i`. -/
def coordinateLineSubstitution (c : Fin k) (b : Fin k → F) :
    Fin k → Polynomial F :=
  fun i => if i = c then Polynomial.X else Polynomial.C (b i)

omit [Fintype F] [DecidableEq F] in
/-- Each coordinate of the line substitution is constant or linear. -/
theorem coordinateLineSubstitution_natDegree_le_one
    (c : Fin k) (b : Fin k → F) (i : Fin k) :
    (coordinateLineSubstitution (F := F) (k := k) c b i).natDegree ≤ 1 := by
  unfold coordinateLineSubstitution
  by_cases hi : i = c <;> simp [hi]

/-- Restrict `D : MvPolynomial (Fin k) F` to the coordinate-`c` line through `b`. -/
def coordinateLineRestriction (c : Fin k) (b : Fin k → F)
    (D : MvPolynomial (Fin k) F) : Polynomial F :=
  MvPolynomial.aeval (coordinateLineSubstitution (F := F) (k := k) c b) D

omit [Fintype F] [DecidableEq F] in
/-- Evaluating the coordinate-line restriction at `t` evaluates `D` at the point
`b` updated to value `t` in coordinate `c`. -/
theorem eval_coordinateLineRestriction
    (c : Fin k) (b : Fin k → F) (D : MvPolynomial (Fin k) F) (t : F) :
    Polynomial.eval t (coordinateLineRestriction (F := F) (k := k) c b D) =
      MvPolynomial.eval (Function.update b c t) D := by
  unfold coordinateLineRestriction
  change Polynomial.aeval t
      (MvPolynomial.aeval (coordinateLineSubstitution (F := F) (k := k) c b) D) =
    MvPolynomial.aeval (Function.update b c t) D
  rw [MvPolynomial.comp_aeval_apply]
  apply congrArg (fun φ : Fin k → F => MvPolynomial.aeval φ D)
  funext i
  by_cases hi : i = c
  · subst hi
    simp [coordinateLineSubstitution]
  · rw [Function.update_of_ne hi]
    simp [coordinateLineSubstitution, hi]

omit [Fintype F] [DecidableEq F] in
/-- The coordinate-`c` line restriction of a monomial has univariate degree at
most the monomial's total degree. -/
theorem coordinateLineRestriction_monomial_natDegree_le
    (c : Fin k) (b : Fin k → F) (m : Fin k →₀ ℕ) (a : F) :
    (MvPolynomial.aeval (coordinateLineSubstitution (F := F) (k := k) c b)
        (MvPolynomial.monomial m a)).natDegree ≤
      monomialTotalDegree m := by
  classical
  rw [MvPolynomial.aeval_monomial]
  calc
    (algebraMap F (Polynomial F) a *
        m.prod fun i e => coordinateLineSubstitution (F := F) (k := k) c b i ^ e).natDegree
        ≤ (algebraMap F (Polynomial F) a).natDegree +
            (m.prod fun i e =>
              coordinateLineSubstitution (F := F) (k := k) c b i ^ e).natDegree :=
          Polynomial.natDegree_mul_le
    _ = (m.prod fun i e =>
            coordinateLineSubstitution (F := F) (k := k) c b i ^ e).natDegree := by
          simp
    _ ≤ ∑ i ∈ m.support,
          (coordinateLineSubstitution (F := F) (k := k) c b i ^ m i).natDegree :=
          Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ i ∈ m.support,
          m i * (coordinateLineSubstitution (F := F) (k := k) c b i).natDegree :=
          Finset.sum_le_sum fun i _hi => Polynomial.natDegree_pow_le
    _ ≤ ∑ i ∈ m.support, m i * 1 :=
          Finset.sum_le_sum fun i _hi =>
            Nat.mul_le_mul_left (m i)
              (coordinateLineSubstitution_natDegree_le_one (F := F) (k := k) c b i)
    _ = monomialTotalDegree m := by
          simp [monomialTotalDegree, Finsupp.sum]

omit [Fintype F] [DecidableEq F] in
/-- Restricting to a coordinate line does not increase degree: the univariate
restriction has natDegree at most the multivariate total degree. -/
theorem coordinateLineRestriction_natDegree_le_totalDegree
    (c : Fin k) (b : Fin k → F) (D : MvPolynomial (Fin k) F) :
    (coordinateLineRestriction (F := F) (k := k) c b D).natDegree ≤ D.totalDegree := by
  classical
  unfold coordinateLineRestriction
  calc
    (MvPolynomial.aeval (coordinateLineSubstitution (F := F) (k := k) c b) D).natDegree =
        (MvPolynomial.aeval (coordinateLineSubstitution (F := F) (k := k) c b)
          (∑ m ∈ D.support,
            MvPolynomial.monomial m ((D).coeff (m)))).natDegree := by
          rw [← MvPolynomial.as_sum D]
    _ =
        (∑ m ∈ D.support,
          MvPolynomial.aeval (coordinateLineSubstitution (F := F) (k := k) c b)
            (MvPolynomial.monomial m ((D).coeff (m)))).natDegree := by
          rw [MvPolynomial.aeval_sum]
    _ ≤ D.totalDegree := by
          apply Polynomial.natDegree_sum_le_of_forall_le
          intro m hm
          exact (coordinateLineRestriction_monomial_natDegree_le
            (F := F) (k := k) c b m ((D).coeff (m))).trans
            (MvPolynomial.le_totalDegree hm)

/-! ## Per-line and whole-carrier vanishing (the cross-family Schwartz–Zippel) -/

/--
**Per-line Schwartz–Zippel (Lemma 7.3).**

If the restriction of `D` to the coordinate-`c` line through base `b` has
univariate degree `≤ d` (the paper's "`Q|l` has degree at most `d`") and vanishes
at more than `d` distinct values (the `d + 1` intersection points `l ∩ sᵢ`), then
`D` vanishes at *every* point of that line.
-/
theorem mvPolynomial_zero_on_coordinateLine_of_natDegree_le
    (c : Fin k) (b : Fin k → F) (D : MvPolynomial (Fin k) F) {d : ℕ}
    {S : Finset F}
    (hdeg : (coordinateLineRestriction (F := F) (k := k) c b D).natDegree ≤ d)
    (hcard : d < S.card)
    (hzero : ∀ t : F, t ∈ S →
      MvPolynomial.eval (Function.update b c t) D = 0) :
    ∀ t : F, MvPolynomial.eval (Function.update b c t) D = 0 := by
  classical
  have hroots :
      ∀ t : F, t ∈ S →
        Polynomial.eval t (coordinateLineRestriction (F := F) (k := k) c b D) = 0 := by
    intro t ht
    rw [eval_coordinateLineRestriction]
    exact hzero t ht
  have hpoly :
      coordinateLineRestriction (F := F) (k := k) c b D = 0 :=
    PCP.polynomial_eq_zero_of_natDegree_lt_root_finset_card
      (coordinateLineRestriction (F := F) (k := k) c b D) S hroots
      (lt_of_le_of_lt hdeg hcard)
  intro t
  rw [← eval_coordinateLineRestriction, hpoly]
  simp

/--
**Whole-carrier (pointwise) vanishing from per-line vanishing.**

If, for every base point `b`, the restriction of `D` to the coordinate-`c` line
through `b` has degree `≤ d` and vanishes on a fixed node set `S` of size `> d`,
then `D` vanishes at every chart point.  This is the "ranging over all lines
`l ⊆ s'ⱼ`" step of Lemma 7.3.

The conclusion is pointwise vanishing, not `D = 0`: over a finite field a nonzero
polynomial can vanish everywhere.
-/
theorem mvPolynomial_eval_eq_zero_of_coordinateLine_vanishing
    (c : Fin k) (D : MvPolynomial (Fin k) F) {d : ℕ} {S : Finset F}
    (hcard : d < S.card)
    (hdeg : ∀ b : Fin k → F,
      (coordinateLineRestriction (F := F) (k := k) c b D).natDegree ≤ d)
    (hzero : ∀ b : Fin k → F, ∀ t : F, t ∈ S →
      MvPolynomial.eval (Function.update b c t) D = 0) :
    ∀ x : Fin k → F, MvPolynomial.eval x D = 0 := by
  classical
  intro x
  have hline :=
    mvPolynomial_zero_on_coordinateLine_of_natDegree_le
      (F := F) (k := k) c x D (d := d) (S := S) (hdeg x) hcard (hzero x)
  have := hline (x c)
  rwa [Function.update_eq_self] at this

/-! ## The single intersection point: interpolation + consistency ⇒ node agreement

The node-agreement hypothesis of the carrier lemma below is, point-by-point, the
paper's "`Q|l` and `A(s'ⱼ)` identify on `l ∩ sᵢ`".  At one
intersection point — an ambient point lying on the carriers of both `s'` and the
first-family member `sᵢ`, parameterised by chart coordinates `x'` on `s'` and `xᵢ`
on `sᵢ` — that agreement is the two-step chain:

* (interpolation) `Q` explains `sᵢ` on its carrier, so `Q` at the point equals
  `localPolynomial sᵢ` evaluated at `xᵢ`; and
* (clique consistency) the two local decoders agree on the shared ambient point,
  so `localPolynomial sᵢ` at `xᵢ` equals `localPolynomial s'` at `x'`.

Chaining gives `eval x' (localPolynomial s') = eval (point_{s'} x') Q`, which is
exactly one node of the carrier lemma's `hagree`. -/

omit [DecidableEq F] in
/-- `LocalValue` at a represented chart point reduces to the chart evaluation, for
*any* carrier-membership proof (the proof enters only through a subtype and is
irrelevant). -/
theorem plowDimFixedCoreSection8LocalValue_point_of_eq
    {K : Type*} [Field K] [Algebra K F] [Fintype K] [Fintype Kˣ] [Fintype Fˣ]
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (i : PlowDimRepresentedHyperplaneIndex K F k)
    (x : ManifoldAmbient F k) (p : ManifoldAmbient F (k + 1))
    (hp : p = (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).point x)
    (hmem : p ∈ (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).carrier) :
    plowDimFixedCoreSection8LocalValue
        (K := K) (F := F) (k := k) localPolynomial i p hmem =
      MvPolynomial.eval x (localPolynomial i) := by
  subst hp
  exact plowDimFixedCoreSection8LocalValue_point
    (K := K) (F := F) (k := k) localPolynomial i x

omit [DecidableEq F] in
/--
**One intersection point of the cross-family argument (Lemma 7.3).**

Let `sᵢ` be a first-family member and `s'` a second-family member, and let a
single ambient point be represented in both charts: `point_{s'} x' = point_{sᵢ} xᵢ`.
From interpolation on `sᵢ` (`plowDimFixedCoreSection8PairExplains localPolynomial Q sᵢ`)
and clique consistency (`plowDimFixedCoreSection8Consistent localPolynomial sᵢ s'`),
the candidate `Q` and the local decoder of `s'` agree at `x'`.
-/
theorem eval_eq_eval_point_of_pairExplains_of_consistent
    {K : Type*} [Field K] [Algebra K F] [Fintype K] [Fintype Kˣ] [Fintype Fˣ]
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (Q : MvPolynomial (Fin (k + 1)) F)
    (si s' : PlowDimRepresentedHyperplaneIndex K F k)
    (xi x' : Fin k → F)
    (hpoint :
      (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) s').point x' =
        (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) si).point xi)
    (hexplains :
      plowDimFixedCoreSection8PairExplains
        (K := K) (F := F) (k := k) localPolynomial Q si)
    (hconsistent :
      plowDimFixedCoreSection8Consistent
        (K := K) (F := F) (k := k) localPolynomial si s') :
    MvPolynomial.eval x' (localPolynomial s') =
      MvPolynomial.eval
        ((plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) s').point x') Q := by
  classical
  -- The shared ambient point and its membership in both carriers.
  have hp_si :
      (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) si).point xi =
        (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) si).point xi := rfl
  have hmem_si :
      (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) si).point xi ∈
        (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) si).carrier :=
    (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) si).point_mem_carrier xi
  have hmem_s' :
      (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) si).point xi ∈
        (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) s').carrier := by
    rw [← hpoint]
    exact (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) s').point_mem_carrier x'
  -- Clique consistency at the shared ambient point, in `LocalValue` form.
  have hcons :=
    hconsistent _ hmem_si hmem_s'
  -- Read off both `LocalValue`s through their charts.
  have hval_si :=
    plowDimFixedCoreSection8LocalValue_point_of_eq
      (K := K) (F := F) (k := k) localPolynomial si xi
      ((plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) si).point xi)
      rfl hmem_si
  have hval_s' :=
    plowDimFixedCoreSection8LocalValue_point_of_eq
      (K := K) (F := F) (k := k) localPolynomial s' x'
      ((plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) si).point xi)
      hpoint.symm hmem_s'
  -- Consistency: the two chart evaluations of the local decoders coincide.
  have hlocal_eq :
      MvPolynomial.eval xi (localPolynomial si) =
        MvPolynomial.eval x' (localPolynomial s') := by
    rw [← hval_si, ← hval_s']
    exact hcons
  -- Interpolation: `Q` explains `sᵢ` at `xᵢ`.
  have hinterp :=
    hexplains xi
  -- Chain: `eval x' local s'  =  eval xᵢ local sᵢ  =  eval (point_{sᵢ} xᵢ) Q
  --        =  eval (point_{s'} x') Q`.
  rw [← hlocal_eq, hinterp, hpoint]

/-! ## The paper's conclusion: carrier agreement (`pairExplains`) -/

/--
**Cross-family carrier agreement (Lemma 7.3).**

Let `Q` be the candidate ambient polynomial and `s'` a selected-family vertex.
Suppose along one chart direction `c` (the abstract `y_k`-direction inside `s'`):

* (degree) for every base chart point `b`, the carrier difference of `Q` against
  the local decoder of `s'` restricts to a univariate of degree `≤ d` (the
  paper's "`Q|l` has degree at most `d`"); and
* (node agreement) there is a fixed node set `S` of size `> d` (the `d + 1`
  intersection points `l ∩ sᵢ`) at which `Q` and the local decoder of `s'` agree
  along every such line.

Then `Q` explains `s'` on its entire carrier:
`plowDimFixedCoreSection8PairExplains localPolynomial Q s'`.
-/
theorem plowDimFixedCoreSection8PairExplains_of_coordinateLine_agreement
    {K : Type*} [Field K] [Algebra K F] [Fintype K]
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (Q : MvPolynomial (Fin (k + 1)) F)
    (s' : PlowDimRepresentedHyperplaneIndex K F k)
    (c : Fin k) {d : ℕ} {S : Finset F}
    (hcard : d < S.card)
    (hdeg : ∀ b : Fin k → F,
      (coordinateLineRestriction (F := F) (k := k) c b
          (localPolynomial s' -
            plowDimRepresentedHyperplanePullbackPolynomial
              (K := K) (F := F) (k := k) s' Q)).natDegree ≤ d)
    (hagree : ∀ b : Fin k → F, ∀ t : F, t ∈ S →
      MvPolynomial.eval (Function.update b c t) (localPolynomial s') =
        MvPolynomial.eval
          ((plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) s').point
            (Function.update b c t)) Q) :
    plowDimFixedCoreSection8PairExplains
      (K := K) (F := F) (k := k) localPolynomial Q s' := by
  classical
  set D :=
    localPolynomial s' -
      plowDimRepresentedHyperplanePullbackPolynomial
        (K := K) (F := F) (k := k) s' Q with hD
  -- The node agreement is exactly the vanishing of `D` on `S`.
  have hzero :
      ∀ b : Fin k → F, ∀ t : F, t ∈ S →
        MvPolynomial.eval (Function.update b c t) D = 0 := by
    intro b t ht
    rw [hD, MvPolynomial.eval_sub,
      eval_plowDimRepresentedHyperplanePullbackPolynomial, sub_eq_zero]
    exact hagree b t ht
  have hDeval :
      ∀ x : Fin k → F, MvPolynomial.eval x D = 0 :=
    mvPolynomial_eval_eq_zero_of_coordinateLine_vanishing
      (F := F) (k := k) c D (d := d) (S := S) hcard hdeg hzero
  -- Pointwise vanishing of the carrier difference is exactly carrier agreement.
  intro x
  have hxzero :
      MvPolynomial.eval x (localPolynomial s') -
          MvPolynomial.eval x
            (plowDimRepresentedHyperplanePullbackPolynomial
              (K := K) (F := F) (k := k) s' Q) = 0 := by
    have := hDeval x
    rwa [hD, MvPolynomial.eval_sub] at this
  rw [sub_eq_zero] at hxzero
  rw [hxzero, eval_plowDimRepresentedHyperplanePullbackPolynomial]

end

end
end PCP.MRLowDegree
