import PCP.RazSafra.Lemma4.Basic
import PCP.RazSafra.Lemma4.Faithful
import PCP.RazSafra.Lemma4.PlaneIncidence
import PCP.RazSafra.Claim3
import PCP.MRLowDegree.Degree.LinearSubstitution
import Mathlib.LinearAlgebra.Lagrange

/-!
# Raz–Safra 1997 — low-degree reconstruction for Lemma 4

This module develops the **reconstruction** direction of RS97 Lemma 4: turning a
*value function* `f : (Fin d → F) → F`, known to be low-degree on a covering
family, into a global degree-`≤r` `MvPolynomial`.  The uniqueness side is
`mv_eq_of_agree_prob_gt` / `rs97_lemma4_unique`; here we supply
the **existence/recovery** statements.

Three layers:

1. **Univariate recovery** (`univariate_unique_of_agree_gt_natDegree`,
   `univariate_eq_of_agree_card_gt`): a function `F → F` that agrees with a
   degree-`≤r` polynomial on *more than `r`* points determines that polynomial
   uniquely — two such polynomials are equal.  This is the univariate
   Schwartz–Zippel root bound.

2. **Multivariate recovery over a large cover** (`mv_unique_of_agree_on_cover`,
   `reconstruct_global_of_realiser`): a degree-`≤r` `g` agreeing with `f` on a
   cover of fraction `> r/|F|` is unique, and *given a realiser* (a degree-`≤r`
   polynomial reproducing `f` on the cover) it is the global reconstruction.
   This restates the Schwartz–Zippel rigidity `mv_eq_of_agree_prob_gt` in the
   `f`/cover language.

3. **Reconstruction from line restrictions** (`reconstructFromLines_spec`): a
   function whose restriction to every
   axis-parallel line is a degree-`≤r` univariate polynomial is the `eval` of an
   `MvPolynomial` of total degree `≤ d·r`.  This has *no* Mathlib analogue over a
   finite field (`MvPolynomial.funext` needs `Infinite`), so the interpolant is
   built by hand here as the tensor-Lagrange grid sum `tensorInterp` over a node
   set of size `min (r+1) |F|`; agreement is the `grid_identity` (tensor
   single-coordinate Lagrange recovery, proved by induction on the interpolated
   coordinate set) and the degree bound is `totalDegree_tensorInterp_le`.

The file also contains the normalized stack interpolation and the affine-plane restriction
lemmas used by the proof of Lemma 4 in Prahladh Harsha's TIFR lecture notes (2009-10,
Lecture 8; the URL is in the docstring of `rs97_lemma4_largePlaneSetClique_exists`).

`f` agreeing with a polynomial on a *set* is the right notion of "low-degree on a
cover"; the line/plane covers of the paper are then a special case fed through
`coversPoint`/`planeCoverFraction`.
-/

namespace PCP.RazSafra
section

open scoped BigOperators
open Probability (eventProb)

noncomputable section

/-! ### Layer 1 — univariate recovery -/

section Univariate

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

open Probability
open Classical in
/--
**Univariate agreement set.**  The points of `F` at which the function `f` agrees
with the polynomial `q`.
-/
def univAgreeSet (f : F → F) (q : Polynomial F) : Finset F :=
  Finset.univ.filter (fun x : F => f x = q.eval x)

/--
**Univariate uniqueness from many agreement points.**  If a function `f : F → F`
agrees with *two* degree-`≤r` polynomials `q₁, q₂` each on a set of *more than
`r`* points — and those two agreement sets share more than `r` points in common —
then `q₁ = q₂`.

We phrase it through a common witness set `s` of size `> r` on which both
polynomials match `f` (hence each other): on `s` we have `q₁.eval x = q₂.eval x`,
so `q₁ - q₂` has `> r ≥ natDegree (q₁ - q₂)` roots, forcing `q₁ = q₂`.
-/
theorem univariate_eq_of_agree_card_gt
    (f : F → F) (q₁ q₂ : Polynomial F) (r : ℕ)
    (h₁ : q₁.natDegree ≤ r) (h₂ : q₂.natDegree ≤ r)
    (s : Finset F) (hs : r < s.card)
    (hsa : ∀ x ∈ s, f x = q₁.eval x) (hsb : ∀ x ∈ s, f x = q₂.eval x) :
    q₁ = q₂ := by
  classical
  by_contra hne
  have hsub_ne : q₁ - q₂ ≠ 0 := sub_ne_zero.mpr hne
  -- Every point of `s` is a root of `q₁ - q₂`.
  have hsub : s ⊆ Finset.univ.filter (fun x : F => Polynomial.eval x (q₁ - q₂) = 0) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Polynomial.eval_sub]
    have := (hsa x hx).symm.trans (hsb x hx)
    -- `q₁.eval x = q₂.eval x`
    rw [sub_eq_zero]
    exact this
  -- The root set has `> r` elements, contradicting the degree bound.
  have hcard_le := PCP.polynomial_rootSet_card_le_natDegree (q₁ - q₂) hsub_ne
  have hdeg : (q₁ - q₂).natDegree ≤ r :=
    le_trans (Polynomial.natDegree_sub_le q₁ q₂) (max_le h₁ h₂)
  have : s.card ≤ r := le_trans (Finset.card_le_card hsub) (le_trans hcard_le hdeg)
  omega

/--
**Univariate uniqueness via the agreement-probability threshold.**  Two
degree-`≤r` polynomials that both agree with `f` on *more than an `r/|F|`
fraction* of `F` (witnessed by a common agreement set above the threshold) are
equal.  This is the probabilistic form of `univariate_eq_of_agree_card_gt`.
-/
theorem univariate_unique_of_agree_gt_natDegree
    (f : F → F) (q₁ q₂ : Polynomial F) (r : ℕ)
    (h₁ : q₁.natDegree ≤ r) (h₂ : q₂.natDegree ≤ r)
    (hgt : (r : ℝ) / (Fintype.card F : ℝ)
        < eventProb (fun x : F => f x = q₁.eval x ∧ f x = q₂.eval x)) :
    q₁ = q₂ := by
  classical
  -- The agreement event is membership in a finite set; its size exceeds `r`.
  set s : Finset F := Finset.univ.filter (fun x : F => f x = q₁.eval x ∧ f x = q₂.eval x)
    with hsdef
  have hev : (fun x : F => f x = q₁.eval x ∧ f x = q₂.eval x)
      = (fun x : F => x ∈ s) := by
    funext x; simp only [hsdef, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hev, Probability.eventProb_mem_finset] at hgt
  have hFpos : (0 : ℝ) < (Fintype.card F : ℝ) := by
    have := Fintype.card_pos (α := F); exact_mod_cast this
  have hcard_gt : (r : ℝ) < (s.card : ℝ) :=
    (div_lt_div_iff_of_pos_right hFpos).mp hgt
  have hcard : r < s.card := by exact_mod_cast hcard_gt
  refine univariate_eq_of_agree_card_gt f q₁ q₂ r h₁ h₂ s hcard ?_ ?_
  · intro x hx; exact ((Finset.mem_filter.mp hx).2).1
  · intro x hx; exact ((Finset.mem_filter.mp hx).2).2

end Univariate

/-! ### Layer 2 — multivariate recovery over a large cover

The value function `f : (Fin d → F) → F` is "low-degree on a cover" when there is
a degree-`≤r` `g` reproducing `f` at every covered point.  The cover here is any
predicate `cover : (Fin d → F) → Prop` whose `eventProb` exceeds `r/|F|`.  Two
realisers agree on the cover, hence everywhere (`mv_eq_of_agree_prob_gt`), so the
reconstruction is unique; and the realiser, if it exists, *is* the
reconstruction.
-/

section Multivariate

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {d : ℕ}

/--
**Agreement with `f` on the cover.**  `g` realises the value function `f` on the
covered region: `eval x g = f x` at every covered `x`.
-/
def RealisesOnCover (f : (Fin d → F) → F) (cover : (Fin d → F) → Prop)
    (g : MvPolynomial (Fin d) F) : Prop :=
  ∀ x : (Fin d → F), cover x → MvPolynomial.eval x g = f x

omit [Fintype F] [DecidableEq F] in
/-- Two realisers of the same `f` on the cover agree at every covered point. -/
theorem realisers_agree_on_cover
    {f : (Fin d → F) → F} {cover : (Fin d → F) → Prop}
    {g₁ g₂ : MvPolynomial (Fin d) F}
    (h₁ : RealisesOnCover f cover g₁) (h₂ : RealisesOnCover f cover g₂)
    {x : Fin d → F} (hx : cover x) :
    MvPolynomial.eval x g₁ = MvPolynomial.eval x g₂ := by
  rw [h₁ x hx, h₂ x hx]

/--
**Uniqueness of the global reconstruction.**  If the cover has `eventProb`
exceeding `r/|F|`, any two degree-`≤r` polynomials realising `f` on the cover are
equal.  (The probabilistic form of `mv_eq_of_agree_prob_gt`.)
-/
theorem mv_unique_of_agree_on_cover
    (f : (Fin d → F) → F) (cover : (Fin d → F) → Prop) (r : ℕ)
    (hcover : (r : ℝ) / (Fintype.card F : ℝ) < eventProb cover)
    {g₁ g₂ : MvPolynomial (Fin d) F}
    (hg₁ : g₁.totalDegree ≤ r) (hg₂ : g₂.totalDegree ≤ r)
    (h₁ : RealisesOnCover f cover g₁) (h₂ : RealisesOnCover f cover g₂) :
    g₁ = g₂ := by
  refine mv_eq_of_agree_prob_gt g₁ g₂ r hg₁ hg₂ ?_
  refine lt_of_lt_of_le hcover ?_
  unfold mvAgreementProb
  refine Probability.eventProb_mono ?_
  intro x hx
  exact realisers_agree_on_cover h₁ h₂ hx

/--
**Reconstruction from a realiser (existence + uniqueness).**  Given a value
function `f` low-degree on a cover that exceeds the `r/|F|` threshold — witnessed
by a degree-`≤r` realiser `g` — there exists *exactly one* degree-`≤r`
`MvPolynomial` reproducing `f` on the cover, namely `g`.

The realiser carries existence (the interpolation content), the threshold carries
uniqueness.
-/
theorem reconstruct_global_of_realiser
    (f : (Fin d → F) → F) (cover : (Fin d → F) → Prop) (r : ℕ)
    (hcover : (r : ℝ) / (Fintype.card F : ℝ) < eventProb cover)
    (hreal : ∃ g : MvPolynomial (Fin d) F, g.totalDegree ≤ r ∧ RealisesOnCover f cover g) :
    ∃ g : MvPolynomial (Fin d) F, g.totalDegree ≤ r ∧ RealisesOnCover f cover g ∧
      (∀ g' : MvPolynomial (Fin d) F, g'.totalDegree ≤ r →
        RealisesOnCover f cover g' → g' = g) := by
  obtain ⟨g, hg, hreal⟩ := hreal
  refine ⟨g, hg, hreal, ?_⟩
  intro g' hg' hreal'
  exact mv_unique_of_agree_on_cover f cover r hcover hg' hg hreal' hreal

/--
**Reconstruction specialized to the plane cover (RS97 Lemma 4, `f`-form).**  When
the cover is the union of the planes of a clique `Y` and `f` is the table value
function, the reconstruction statement is exactly the existence+uniqueness of the
global degree-`≤r` encoding, fed by a realiser.

Here `cover x := ∃ p ∈ Y, AffPlane.mem p x` and a realiser is a degree-`≤r` `g`
reproducing the per-point table value at every covered point.
-/
theorem reconstruct_global_planeCover
    (Y : Finset (AffPlane F d)) (f : (Fin d → F) → F) (r : ℕ)
    (hcover : (r : ℝ) / (Fintype.card F : ℝ) < planeCoverFraction Y)
    (hreal : ∃ g : MvPolynomial (Fin d) F, g.totalDegree ≤ r ∧
      RealisesOnCover f (fun x => ∃ p ∈ Y, AffPlane.mem p x) g) :
    ∃ g : MvPolynomial (Fin d) F, g.totalDegree ≤ r ∧
      RealisesOnCover f (fun x => ∃ p ∈ Y, AffPlane.mem p x) g ∧
      (∀ g' : MvPolynomial (Fin d) F, g'.totalDegree ≤ r →
        RealisesOnCover f (fun x => ∃ p ∈ Y, AffPlane.mem p x) g' → g' = g) := by
  refine reconstruct_global_of_realiser f (fun x => ∃ p ∈ Y, AffPlane.mem p x) r ?_ hreal
  -- `planeCoverFraction` is exactly this `eventProb`.
  simpa [planeCoverFraction] using hcover

end Multivariate

/-! ### Layer 3 — reconstruction from line restrictions

A value function `f : (Fin d → F) → F` is
**low-degree on lines** (degree `≤ r`) if its restriction to every axis-parallel
line is a univariate polynomial of degree `≤ r`.  The classical multivariate
characterization is: such an `f` is the `eval` of an `MvPolynomial` of
per-variable degree `≤ r` (hence total degree `≤ d·r`).

Mathlib has **no** lemma for this over a finite field: `MvPolynomial.funext`
requires `Infinite R`, and there is no native multivariate Lagrange interpolation.
The interpolant is built below by tensor-product univariate Lagrange interpolation
along the coordinates, with agreement proved by coordinate induction.

`tensorInterp`, `grid_identity`, and `totalDegree_tensorInterp_le` supply the
construction, agreement, and degree estimate used by `reconstructFromLines_spec`.
The resulting total-degree bound is `d * r`.
-/

section LineRestrictions

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {d : ℕ}

/--
**Axis-parallel line through `x` in direction `i`.**  The points obtained by
varying coordinate `i` of `x` over `F`, keeping all others fixed.  Concretely the
`AffLine` with base `x` and direction the `i`-th standard basis vector.
-/
def axisLine (x : Fin d → F) (i : Fin d) : AffLine F d where
  base := x
  dir := fun j => if j = i then 1 else 0

/--
**`f` is degree-`≤r` on every axis-parallel line.**  For each base point `x` and
each coordinate `i`, the univariate function `t ↦ f (line point)` equals a
polynomial of degree `≤ r`.
-/
def LowDegreeOnLines (f : (Fin d → F) → F) (r : ℕ) : Prop :=
  ∀ (x : Fin d → F) (i : Fin d),
    ∃ q : Polynomial F, q.natDegree ≤ r ∧
      ∀ t : F, f ((axisLine x i).pointAt t) = q.eval t

omit [Fintype F] [DecidableEq F] in
/-- The `j`-th coordinate of a point on `axisLine x i` at parameter `t`: it is
`x j` for `j ≠ i` and `x i + t` for `j = i`. -/
@[simp] lemma axisLine_pointAt_apply (x : Fin d → F) (i : Fin d) (t : F) (j : Fin d) :
    (axisLine x i).pointAt t j = if j = i then x i + t else x j := by
  unfold axisLine AffLine.pointAt
  by_cases h : j = i
  · subst h; simp
  · simp [h]

/-! #### Building blocks for the multivariate interpolant -/

omit [Fintype F] [DecidableEq F] in
open Polynomial in
/--
**Coordinate embedding evaluation.**  Embedding a univariate polynomial `p` into
variable `i` (via `aeval (X i)`) and then evaluating the multivariate result at
`x` is the same as evaluating `p` at `x i`.
-/
lemma eval_aeval_X_coord (p : Polynomial F) (i : Fin d) (x : Fin d → F) :
    MvPolynomial.eval x (Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin d) F) p)
      = p.eval (x i) := by
  rw [show MvPolynomial.eval x = (MvPolynomial.aeval x).toRingHom from rfl]
  rw [← Polynomial.coe_aeval_eq_eval]
  rw [show (MvPolynomial.aeval x).toRingHom
        ((Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin d) F)) p)
        = ((MvPolynomial.aeval x).comp (Polynomial.aeval (MvPolynomial.X i))) p from rfl]
  congr 1
  apply Polynomial.algHom_ext
  simp

omit [Fintype F] [DecidableEq F] in
open Polynomial in
/--
**`f` is degree-`≤r` in each single coordinate (update form).**  Fixing all
coordinates except `i` to the values of `x` and varying coordinate `i`, the
resulting univariate function is a polynomial of degree `≤ r`.  This re-expresses
`LowDegreeOnLines` with `Function.update` in place of the affine line
parametrization.
-/
lemma lowDegreeOnLines_update (f : (Fin d → F) → F) (r : ℕ) (hr : LowDegreeOnLines f r)
    (x : Fin d → F) (i : Fin d) :
    ∃ q : Polynomial F, q.natDegree ≤ r ∧ ∀ u : F, f (Function.update x i u) = q.eval u := by
  obtain ⟨q, hqdeg, hq⟩ := hr x i
  refine ⟨q.comp (Polynomial.X - Polynomial.C (x i)), ?_, ?_⟩
  · calc (q.comp (Polynomial.X - Polynomial.C (x i))).natDegree
        ≤ q.natDegree * (Polynomial.X - Polynomial.C (x i)).natDegree :=
          Polynomial.natDegree_comp_le
      _ ≤ q.natDegree * 1 := by
          gcongr
          exact Polynomial.natDegree_X_sub_C_le _
      _ = q.natDegree := by ring
      _ ≤ r := hqdeg
  · intro u
    have hxi := hq (u - x i)
    rw [Polynomial.eval_comp]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [← hxi]
    congr 1
    ext j
    rw [axisLine_pointAt_apply]
    by_cases h : j = i
    · subst h; simp
    · simp [h]

omit [Fintype F] in
open Polynomial in
/--
**Single-coordinate Lagrange recovery (function level).**  If `f` is degree-`≤r`
in coordinate `i` and `s` is a node set with `> r` points, then the value `f x`
is recovered from the values `f (Function.update x i a)` over the nodes `a ∈ s`
weighted by the Lagrange basis evaluated at `x i`.
-/
lemma coord_lagrange_recovery (f : (Fin d → F) → F) (r : ℕ) (hr : LowDegreeOnLines f r)
    (s : Finset F) (hs : r < s.card) (x : Fin d → F) (i : Fin d) :
    f x = ∑ a ∈ s, (Lagrange.basis s id a).eval (x i) * f (Function.update x i a) := by
  obtain ⟨q, hqdeg, hq⟩ := lowDegreeOnLines_update f r hr x i
  have hxupd : f x = f (Function.update x i (x i)) := by rw [Function.update_eq_self]
  rw [hxupd]
  set g : F → F := fun u => f (Function.update x i u) with hg
  have hgq : ∀ t, g t = q.eval t := hq
  have hdeg : q.degree < s.card := by
    calc q.degree ≤ (q.natDegree : WithBot ℕ) := Polynomial.degree_le_natDegree
    _ ≤ (r : WithBot ℕ) := by exact_mod_cast hqdeg
    _ < (s.card : WithBot ℕ) := by exact_mod_cast hs
  have hinj : Set.InjOn (id : F → F) s := Set.injOn_id _
  have hQ : q = Lagrange.interpolate s id (fun a => q.eval (id a)) :=
    Lagrange.eq_interpolate hinj hdeg
  show g (x i) = _
  rw [hgq (x i)]
  conv_lhs => rw [hQ]
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Polynomial.eval_mul, Polynomial.eval_C]
  show _ = eval (x i) (Lagrange.basis s id a) * g a
  rw [hgq a]
  simp only [id_eq]
  ring

open Polynomial in
/--
**Single-coordinate Lagrange recovery over all of `F` (free recovery).**  Taking
the node set to be all of `F`, recovery of `f x` from the values
`f (Function.update x i a)` over `a ∈ univ` holds *unconditionally*: every point
is a node, so the interpolant agrees with the restriction everywhere.  No degree
hypothesis is needed.
-/
lemma coord_lagrange_recovery_univ (f : (Fin d → F) → F) (x : Fin d → F) (i : Fin d) :
    f x = ∑ a, (Lagrange.basis (Finset.univ) id a).eval (x i) * f (Function.update x i a) := by
  set g : F → F := fun u => f (Function.update x i u) with hg
  have hxupd : f x = g (x i) := by
    show f x = f (Function.update x i (x i)); rw [Function.update_eq_self]
  rw [hxupd]
  have hinj : Set.InjOn (id : F → F) (Finset.univ : Finset F) := Set.injOn_id _
  have key : g (x i) = (Lagrange.interpolate Finset.univ id g).eval (x i) := by
    have := Lagrange.eval_interpolate_at_node g hinj (Finset.mem_univ (x i))
    simpa only [id_eq] using this.symm
  rw [key, Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Polynomial.eval_mul, Polynomial.eval_C]
  show _ = eval (x i) (Lagrange.basis Finset.univ id a) * g a
  ring

omit [Fintype F] [DecidableEq F] in
open Polynomial in
/--
**Total degree of a coordinate embedding.**  Embedding a univariate polynomial `p`
into the single variable `i` raises its degree to a multivariate total degree of
at most `p.natDegree`.
-/
lemma totalDegree_aeval_X_coord_le (p : Polynomial F) (i : Fin d) :
    (Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin d) F) p).totalDegree
      ≤ p.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine MvPolynomial.totalDegree_finsetSum_le ?_
  intro k hk
  rw [Finset.mem_range] at hk
  calc (p.coeff k • (MvPolynomial.X i : MvPolynomial (Fin d) F) ^ k).totalDegree
      ≤ ((MvPolynomial.X i : MvPolynomial (Fin d) F) ^ k).totalDegree :=
        MvPolynomial.totalDegree_smul_le _ _
    _ ≤ k * (MvPolynomial.X i : MvPolynomial (Fin d) F).totalDegree :=
        MvPolynomial.totalDegree_pow _ _
    _ = k * 1 := by rw [MvPolynomial.totalDegree_X]
    _ = k := by ring
    _ ≤ p.natDegree := by omega

/--
**Coordinate-grid partition.**  Summing over the product grid `piFinset t` is the
same as first choosing the `i`-th coordinate from `t i` and then summing over the
product grid with the `i`-th factor pinned to that value.
-/
lemma piFinset_toggle_partition
    (i : Fin d) (t : Fin d → Finset F) (G : (Fin d → F) → F) :
    ∑ c ∈ Fintype.piFinset t, G c
    = ∑ a ∈ t i, ∑ c ∈ Fintype.piFinset (Function.update t i ({a} : Finset F)), G c := by
  rw [← Finset.sum_fiberwise (Fintype.piFinset t) (fun c => c i) G]
  rw [show (∑ j, ∑ c ∈ {c ∈ Fintype.piFinset t | c i = j}, G c)
        = ∑ j ∈ t i, ∑ c ∈ {c ∈ Fintype.piFinset t | c i = j}, G c from ?_]
  · apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr ?_ (fun _ _ => rfl)
    ext c
    simp only [Finset.mem_filter, Fintype.mem_piFinset]
    constructor
    · rintro ⟨hc, hci⟩
      intro j
      by_cases h : j = i
      · subst h; rw [hci]; simp
      · rw [Function.update_of_ne h]; exact hc j
    · intro hc
      have hci : c i = a := by
        have := hc i; rw [Function.update_self] at this; simpa using this
      refine ⟨?_, hci⟩
      intro j
      by_cases h : j = i
      · subst h; rwa [hci]
      · have := hc j; rwa [Function.update_of_ne h] at this
  · symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro a _ ha
    rw [Finset.sum_eq_zero]
    intro c hc
    simp only [Finset.mem_filter, Fintype.mem_piFinset] at hc
    exact absurd (hc.2 ▸ hc.1 i) ha

open Polynomial in
/--
**Grid identity (tensor Lagrange recovery).**  Given a node set `s` and the
single-coordinate recovery hypothesis `hrec`, the value `f x` equals the
tensor-Lagrange sum over the grid `s^C` for any coordinate subset `C`.  At
`C = univ` this expresses `f x` as the evaluation of the interpolant.
-/
lemma grid_identity (f : (Fin d → F) → F) (s : Finset F)
    (hrec : ∀ (x : Fin d → F) (i : Fin d),
      f x = ∑ a ∈ s, (Lagrange.basis s id a).eval (x i) * f (Function.update x i a))
    (C : Finset (Fin d)) (x : Fin d → F) :
    f x = ∑ c ∈ Fintype.piFinset (fun i => if i ∈ C then s else ({x i} : Finset F)),
            (∏ i ∈ C, (Lagrange.basis s id (c i)).eval (x i)) * f c := by
  induction C using Finset.induction generalizing x with
  | empty =>
      have hpi : (Fintype.piFinset
          (fun i => if i ∈ (∅ : Finset (Fin d)) then s else ({x i} : Finset F)))
          = {x} := by
        ext c
        simp only [Finset.notMem_empty, ite_false, Fintype.mem_piFinset, Finset.mem_singleton]
        constructor
        · intro h; funext i; exact h i
        · intro h i; rw [h]
      rw [hpi]; simp
  | insert i C hiC ih =>
      rw [hrec x i]
      have step : ∀ a ∈ s,
          (Lagrange.basis s id a).eval (x i) * f (Function.update x i a)
          = ∑ c ∈ Fintype.piFinset
              (fun j => if j ∈ C then s else ({(Function.update x i a) j} : Finset F)),
              (Lagrange.basis s id a).eval (x i) *
              ((∏ j ∈ C, (Lagrange.basis s id (c j)).eval ((Function.update x i a) j)) * f c) := by
        intro a _
        rw [ih (Function.update x i a), Finset.mul_sum]
      rw [Finset.sum_congr rfl step]
      rw [piFinset_toggle_partition i (fun j => if j ∈ insert i C then s else ({x j} : Finset F))]
      rw [ite_eq_left (Finset.mem_insert_self i C)]
      apply Finset.sum_congr rfl
      intro a _
      have hset : (Function.update
            (fun j => if j ∈ insert i C then s else ({x j} : Finset F)) i ({a} : Finset F))
          = (fun j => if j ∈ C then s else ({(Function.update x i a) j} : Finset F)) := by
        funext j
        by_cases hj : j = i
        · subst hj; rw [Function.update_self]; simp [hiC, Function.update_self]
        · rw [Function.update_of_ne hj]
          simp only [Finset.mem_insert, hj, false_or, Function.update_of_ne hj]
      rw [hset]
      apply Finset.sum_congr rfl
      intro c hc
      rw [Fintype.mem_piFinset] at hc
      have hci : c i = a := by
        have := hc i
        simp only [hiC, ite_false, Function.update_self, Finset.mem_singleton] at this
        exact this
      rw [Finset.prod_insert hiC]
      have hprod : (∏ j ∈ C, (Lagrange.basis s id (c j)).eval ((Function.update x i a) j))
          = ∏ j ∈ C, (Lagrange.basis s id (c j)).eval (x j) := by
        apply Finset.prod_congr rfl
        intro j hj
        have hji : j ≠ i := fun h => hiC (h ▸ hj)
        rw [Function.update_of_ne hji]
      rw [hprod, hci]
      ring

open Polynomial in
/--
**The tensor-Lagrange interpolant as an `MvPolynomial`.**  For a node set `s`,
`tensorInterp f s` is the explicit grid sum `∑ c ∈ s^d, C (f c) · ∏ i Lᵢ` whose
`eval` reproduces the grid identity.
-/
noncomputable def tensorInterp (f : (Fin d → F) → F) (s : Finset F) :
    MvPolynomial (Fin d) F :=
  ∑ c ∈ Fintype.piFinset (fun _ : Fin d => s),
    (∏ i : Fin d, Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin d) F)
      (Lagrange.basis s id (c i))) * MvPolynomial.C (f c)

omit [Fintype F] in
open Polynomial in
/-- The `eval` of `tensorInterp f s` at `x` is the grid sum of the identity. -/
lemma eval_tensorInterp (f : (Fin d → F) → F) (s : Finset F) (x : Fin d → F) :
    MvPolynomial.eval x (tensorInterp f s)
      = ∑ c ∈ Fintype.piFinset (fun _ : Fin d => s),
          (∏ i : Fin d, (Lagrange.basis s id (c i)).eval (x i)) * f c := by
  unfold tensorInterp
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [map_mul, MvPolynomial.eval_C, map_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  exact eval_aeval_X_coord (Lagrange.basis s id (c i)) i x

omit [Fintype F] in
open Polynomial in
/-- Total degree bound for `tensorInterp` in terms of the node-set size. -/
lemma totalDegree_tensorInterp_le (f : (Fin d → F) → F) (s : Finset F) :
    (tensorInterp f s).totalDegree ≤ d * (s.card - 1) := by
  unfold tensorInterp
  refine MvPolynomial.totalDegree_finsetSum_le ?_
  intro c hc
  rw [Fintype.mem_piFinset] at hc
  have hinj : Set.InjOn (id : F → F) s := Set.injOn_id _
  calc ((∏ i : Fin d, Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin d) F)
            (Lagrange.basis s id (c i))) * MvPolynomial.C (f c)).totalDegree
      ≤ (∏ i : Fin d, Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin d) F)
            (Lagrange.basis s id (c i))).totalDegree + (MvPolynomial.C (f c)).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
    _ = (∏ i : Fin d, Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin d) F)
            (Lagrange.basis s id (c i))).totalDegree := by
          rw [MvPolynomial.totalDegree_C]; ring
    _ ≤ ∑ i : Fin d, (Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin d) F)
            (Lagrange.basis s id (c i))).totalDegree :=
        MvPolynomial.totalDegree_finsetProd _ _
    _ ≤ ∑ _i : Fin d, (s.card - 1) := by
          apply Finset.sum_le_sum
          intro i _
          refine le_trans (totalDegree_aeval_X_coord_le _ i) ?_
          rw [Lagrange.natDegree_basis hinj (hc i)]
    _ = d * (s.card - 1) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring

/--
**Reconstruction from line restrictions.**

If `f : (Fin d → F) → F` is degree-`≤r` on every axis-parallel line, then there
exists an `MvPolynomial g` of total degree `≤ d * r` with `eval x g = f x` for all
`x`, by the tensor-Lagrange construction below.

This is the multivariate characterization "low-degree on every axis line ⇒
low-degree polynomial", with the per-axis-to-total degree bound `d * r`.
RS97 wants total degree `≤ r`; a function of per-variable degree `≤ r` can have total
degree up to `d * r`, so this lemma alone does not give that.

The interpolant is `tensorInterp f s` for a suitable node set `s`; agreement
`eval x g = f x` is `eval_tensorInterp` combined with the `grid_identity` at
`C = univ`, and the degree bound is `totalDegree_tensorInterp_le`.
-/
theorem reconstructFromLines_spec
    (f : (Fin d → F) → F) (r : ℕ) (hr : LowDegreeOnLines f r) :
    ∃ g : MvPolynomial (Fin d) F, g.totalDegree ≤ d * r ∧
      ∀ x : (Fin d → F), MvPolynomial.eval x g = f x := by
  classical
  -- Choose a node set `s` and establish the single-coordinate recovery `hrec`.
  -- Case 1: `r + 1 ≤ |F|` — take `s` of size exactly `r + 1` and recover via the
  -- degree-`≤r` line restriction.  Case 2: `|F| ≤ r` — take `s = univ` and recover
  -- freely (every point is a node).  In both cases `s.card - 1 ≤ r`.
  obtain ⟨s, hcard, hrec⟩ :
      ∃ s : Finset F, s.card - 1 ≤ r ∧
        (∀ (x : Fin d → F) (i : Fin d),
          f x = ∑ a ∈ s, (Lagrange.basis s id a).eval (x i) * f (Function.update x i a)) := by
    by_cases hle : r + 1 ≤ Fintype.card F
    · obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset F))
        (n := r + 1) (by rw [Finset.card_univ]; exact hle)
      refine ⟨s, by omega, ?_⟩
      intro x i
      exact coord_lagrange_recovery f r hr s (by omega) x i
    · refine ⟨Finset.univ, ?_, ?_⟩
      · rw [Finset.card_univ]; omega
      · intro x i
        exact coord_lagrange_recovery_univ f x i
  refine ⟨tensorInterp f s, ?_, ?_⟩
  · exact le_trans (totalDegree_tensorInterp_le f s) (by gcongr)
  · intro x
    rw [eval_tensorInterp f s x]
    have hgrid := grid_identity f s hrec Finset.univ x
    simp only [Finset.mem_univ, ite_true] at hgrid
    exact hgrid.symm

/-! ### Normalized stack interpolation for the TIFR proof of Lemma 4 -/

omit [Fintype F] [DecidableEq F] in
/--
Embed a bivariate polynomial in coordinates `(y,z)` as a trivariate polynomial
in coordinates `(x,y,z)`.
-/
def yzEmbed (P : MvPolynomial (Fin 2) F) : MvPolynomial (Fin 3) F :=
  MvPolynomial.rename (fun i : Fin 2 => Fin.succ i) P

omit [Fintype F] [DecidableEq F] in
@[simp] lemma eval_yzEmbed (P : MvPolynomial (Fin 2) F) (x : Fin 3 → F) :
    MvPolynomial.eval x (yzEmbed P) =
      MvPolynomial.eval (fun i : Fin 2 => x (Fin.succ i)) P := by
  rw [yzEmbed, MvPolynomial.eval_rename]
  simp [Function.comp_def]

omit [Fintype F] [DecidableEq F] in
lemma totalDegree_yzEmbed_le (P : MvPolynomial (Fin 2) F) :
    (yzEmbed P).totalDegree ≤ P.totalDegree :=
  MvPolynomial.totalDegree_rename_le _ P

omit [Fintype F] in
/--
The normalized stack interpolant
`Q(x,y,z) = ∑_{a ∈ S} T a (y,z) * L_a(x)` used in the TIFR proof of RS97
Lemma 4.  The set `S` is the selected `x`-stack coordinate set.
-/
noncomputable def verticalStackInterpolant
    (S : Finset F) (T : F → MvPolynomial (Fin 2) F) :
    MvPolynomial (Fin 3) F :=
  ∑ a ∈ S,
    Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 3) F)
      (Lagrange.basis S id a) * yzEmbed (T a)

omit [Fintype F] in
open Polynomial in
/--
The vertical-stack interpolant has total degree at most `2*r` when the selected
stack has `r+1` planes and each bivariate table has total degree at most `r`.
-/
theorem verticalStackInterpolant_totalDegree_le_two_mul
    (S : Finset F) (T : F → MvPolynomial (Fin 2) F) (r : ℕ)
    (hcard : S.card = r + 1)
    (hTdeg : ∀ a ∈ S, (T a).totalDegree ≤ r) :
    (verticalStackInterpolant S T).totalDegree ≤ 2 * r := by
  classical
  unfold verticalStackInterpolant
  refine MvPolynomial.totalDegree_finsetSum_le ?_
  intro a ha
  have hinj : Set.InjOn (id : F → F) S := Set.injOn_id _
  calc
    (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 3) F)
          (Lagrange.basis S id a) * yzEmbed (T a)).totalDegree
        ≤ (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 3) F)
              (Lagrange.basis S id a)).totalDegree +
            (yzEmbed (T a)).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
    _ ≤ (S.card - 1) + r := by
          exact add_le_add
            (by
              refine le_trans (totalDegree_aeval_X_coord_le
                (Lagrange.basis S id a) 0) ?_
              rw [Lagrange.natDegree_basis hinj ha])
            ((totalDegree_yzEmbed_le (T a)).trans (hTdeg a ha))
    _ = 2 * r := by
          rw [hcard]
          omega

omit [Fintype F] in
open Polynomial in
/--
Pointwise evaluation of the normalized vertical-stack interpolant as the
corresponding univariate Lagrange sum in the `x` coordinate.
-/
theorem eval_verticalStackInterpolant
    (S : Finset F) (T : F → MvPolynomial (Fin 2) F)
    (x y z : F) :
    MvPolynomial.eval ![x, y, z] (verticalStackInterpolant S T) =
      ∑ a ∈ S,
        (Lagrange.basis S id a).eval x * MvPolynomial.eval ![y, z] (T a) := by
  classical
  unfold verticalStackInterpolant
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_mul, eval_aeval_X_coord, eval_yzEmbed]
  have hx0 : ![x, y, z] 0 = x := by
    simp
  have hyz : (fun i : Fin 2 => ![x, y, z] (Fin.succ i)) = ![y, z] := by
    funext i
    fin_cases i <;> simp
  rw [hx0, hyz]

omit [Fintype F] in
open Polynomial in
/--
The stack interpolant restricts to the original table on every selected
vertical plane `x = a`.
-/
theorem verticalStackInterpolant_eval_of_mem
    (S : Finset F) (T : F → MvPolynomial (Fin 2) F)
    {a : F} (ha : a ∈ S) (y z : F) :
    MvPolynomial.eval ![a, y, z] (verticalStackInterpolant S T) =
      MvPolynomial.eval ![y, z] (T a) := by
  classical
  rw [eval_verticalStackInterpolant]
  rw [Finset.sum_eq_single a]
  · have hinj : Set.InjOn (id : F → F) (↑S : Set F) := fun _ _ _ _ h => h
    have hself : (Lagrange.basis S id a).eval a = 1 :=
      Lagrange.eval_basis_self (v := id) hinj ha
    rw [hself]
    ring
  · intro b hb hba
    have hbasis : (Lagrange.basis S id b).eval a = 0 :=
      Lagrange.eval_basis_of_ne (s := S) (v := id) hba ha
    rw [hbasis]
    ring
  · intro hnot
    exact False.elim (hnot ha)

omit [Fintype F] in
open Polynomial in
/--
The univariate slice, in the interpolation coordinate `x`, of the normalized
vertical-stack interpolant at a fixed `(y,z)`.
-/
noncomputable def verticalStackFiberPolynomial
    (S : Finset F) (T : F → MvPolynomial (Fin 2) F) (y z : F) :
    Polynomial F :=
  ∑ a ∈ S, Polynomial.C (MvPolynomial.eval ![y, z] (T a)) * Lagrange.basis S id a

omit [Fintype F] in
open Polynomial in
/--
Evaluating the stack interpolant at fixed `(y,z)` is evaluation of its
univariate fiber polynomial in `x`.
-/
theorem eval_verticalStackInterpolant_eq_verticalStackFiberPolynomial
    (S : Finset F) (T : F → MvPolynomial (Fin 2) F)
    (x y z : F) :
    MvPolynomial.eval ![x, y, z] (verticalStackInterpolant S T) =
      (verticalStackFiberPolynomial S T y z).eval x := by
  classical
  rw [eval_verticalStackInterpolant]
  unfold verticalStackFiberPolynomial
  rw [Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Polynomial.eval_mul, Polynomial.eval_C]
  ring

omit [Fintype F] in
open Polynomial in
/--
The fiber polynomial has degree `≤ r` when the selected stack has exactly `r+1`
nodes.
-/
theorem verticalStackFiberPolynomial_natDegree_le
    (S : Finset F) (T : F → MvPolynomial (Fin 2) F) (y z : F) (r : ℕ)
    (hcard : S.card = r + 1) :
    (verticalStackFiberPolynomial S T y z).natDegree ≤ r := by
  classical
  unfold verticalStackFiberPolynomial
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ ?_
  intro a ha
  have hinj : Set.InjOn (id : F → F) (↑S : Set F) := Set.injOn_id _
  calc
    (Polynomial.C (MvPolynomial.eval ![y, z] (T a)) * Lagrange.basis S id a).natDegree
        ≤ (Lagrange.basis S id a).natDegree :=
          Polynomial.natDegree_C_mul_le _ _
    _ = S.card - 1 := Lagrange.natDegree_basis hinj ha
    _ = r := by
          rw [hcard]
          omega

omit [Fintype F] in
open Polynomial in
/-- The fiber polynomial evaluates to the selected plane table at every node. -/
theorem verticalStackFiberPolynomial_eval_of_mem
    (S : Finset F) (T : F → MvPolynomial (Fin 2) F)
    {a : F} (ha : a ∈ S) (y z : F) :
    (verticalStackFiberPolynomial S T y z).eval a =
      MvPolynomial.eval ![y, z] (T a) := by
  rw [← eval_verticalStackInterpolant_eq_verticalStackFiberPolynomial]
  exact verticalStackInterpolant_eval_of_mem S T ha y z

omit [Fintype F] [DecidableEq F] in
/--
The line in bivariate coordinates obtained by fixing the first coordinate and
varying the second: `t ↦ (a,t)`.
-/
def verticalCoordLine (a : F) : AffLine F 2 where
  base := ![a, 0]
  dir := ![0, 1]

omit [Fintype F] [DecidableEq F] in
@[simp] lemma verticalCoordLine_pointAt (a t : F) :
    (verticalCoordLine (F := F) a).pointAt t = ![a, t] := by
  funext i
  fin_cases i <;> simp [verticalCoordLine, AffLine.pointAt]

omit [Fintype F] [DecidableEq F] in
/--
Restricting a bivariate polynomial to `verticalCoordLine a` is evaluation on
the vertical line `t ↦ (a,t)`.
-/
theorem restrictToLine_verticalCoordLine_eval
    (R : MvPolynomial (Fin 2) F) (a t : F) :
    (restrictToLine R (verticalCoordLine (F := F) a)).eval t =
      MvPolynomial.eval ![a, t] R := by
  rw [restrictToLine_eval]
  simp

omit [Fintype F] [DecidableEq F] in
/--
The line in `(x,z)`-coordinates obtained by varying `x` and keeping `z` fixed.
-/
def xzSliceLine (z : F) : AffLine F 2 where
  base := ![0, z]
  dir := ![1, 0]

omit [Fintype F] [DecidableEq F] in
@[simp] lemma xzSliceLine_pointAt (x z : F) :
    (xzSliceLine (F := F) z).pointAt x = ![x, z] := by
  funext i
  fin_cases i <;> simp [xzSliceLine, AffLine.pointAt]

omit [Fintype F] [DecidableEq F] in
/--
Restricting a bivariate polynomial to `xzSliceLine z` is evaluation on the
horizontal line `x ↦ (x,z)`.
-/
theorem restrictToLine_xzSliceLine_eval
    (R : MvPolynomial (Fin 2) F) (x z : F) :
    (restrictToLine R (xzSliceLine (F := F) z)).eval x =
      MvPolynomial.eval ![x, z] R := by
  rw [restrictToLine_eval]
  simp

omit [Fintype F] [DecidableEq F] in
/-- The normalized vertical plane `x = a`, parameterized by `(y,z)`. -/
def xStackPlane (a : F) : AffPlane F 3 where
  base := ![a, 0, 0]
  dir1 := ![0, 1, 0]
  dir2 := ![0, 0, 1]

omit [Fintype F] [DecidableEq F] in
@[simp] lemma xStackPlane_pointAt (a : F) (st : Fin 2 → F) :
    (xStackPlane (F := F) a).pointAt st = ![a, st 0, st 1] := by
  funext i
  fin_cases i <;> simp [xStackPlane, AffPlane.pointAt]

omit [Fintype F] [DecidableEq F] in
/--
If an ambient point has first coordinate `a`, projecting it to the two chart
coordinates of `xStackPlane a` recovers the point.
-/
theorem xStackPlane_pointAt_project_of_coord0_eq
    (a : F) {x : Fin 3 → F} (hx : x 0 = a) :
    (xStackPlane (F := F) a).pointAt ![x 1, x 2] = x := by
  funext i
  fin_cases i <;> simp [hx]

omit [Fintype F] [DecidableEq F] in
/-- The normalized transverse plane `y = b`, parameterized by `(x,z)`. -/
def yStackPlane (b : F) : AffPlane F 3 where
  base := ![0, b, 0]
  dir1 := ![1, 0, 0]
  dir2 := ![0, 0, 1]

omit [Fintype F] [DecidableEq F] in
@[simp] lemma yStackPlane_pointAt (b : F) (st : Fin 2 → F) :
    (yStackPlane (F := F) b).pointAt st = ![st 0, b, st 1] := by
  funext i
  fin_cases i <;> simp [yStackPlane, AffPlane.pointAt]

omit [Fintype F] [DecidableEq F] in
/--
If an ambient point has second coordinate `b`, projecting it to the two chart
coordinates of `yStackPlane b` recovers the point.
-/
theorem yStackPlane_pointAt_project_of_coord1_eq
    (b : F) {x : Fin 3 → F} (hx : x 1 = b) :
    (yStackPlane (F := F) b).pointAt ![x 0, x 2] = x := by
  funext i
  fin_cases i <;> simp [hx]

omit [Fintype F] [DecidableEq F] in
/--
Normalized `x = a` and `y = b` stack planes meet on the line `z ↦ (a,b,z)`.
Pairwise consistency on their intersection is exactly agreement of the two
table polynomials on that line.
-/
theorem planesAgreeOnInter_xStackPlane_yStackPlane_eval
    {Tx Ty : MvPolynomial (Fin 2) F} {a b : F}
    (hagree : planesAgreeOnInter Tx Ty (xStackPlane (F := F) a) (yStackPlane (F := F) b))
    (z : F) :
    MvPolynomial.eval ![a, z] Ty = MvPolynomial.eval ![b, z] Tx := by
  have h := hagree ![a, b, z] ![b, z] ![a, z] (by simp) (by simp)
  exact h.symm

omit [Fintype F] in
/--
Plane-restriction form of `verticalStackInterpolant_eval_of_mem`: the normalized
stack interpolant restricts to the selected table on every selected plane
`x = a`.
-/
theorem verticalStackInterpolant_restrictsTo_xStackPlane
    (S : Finset F) (T : F → MvPolynomial (Fin 2) F)
    {a : F} (ha : a ∈ S) :
    restrictsToPlane (verticalStackInterpolant S T) (xStackPlane (F := F) a) (T a) := by
  intro st
  calc
    MvPolynomial.eval ((xStackPlane (F := F) a).pointAt st) (verticalStackInterpolant S T)
        = MvPolynomial.eval ![a, st 0, st 1] (verticalStackInterpolant S T) := by
          rw [xStackPlane_pointAt]
    _ = MvPolynomial.eval ![st 0, st 1] (T a) :=
          verticalStackInterpolant_eval_of_mem S T ha (st 0) (st 1)
    _ = MvPolynomial.eval st (T a) := by
          have hst : ![st 0, st 1] = st := by
            funext i
            fin_cases i <;> simp
          rw [hst]

open Polynomial in
/--
**Selected transverse-plane agreement in the TIFR interpolation proof.**

Let `Q` be the normalized stack interpolant built from the `r+1` planes
`x = a`, `a ∈ S`.  If a transverse table `R(x,z)` agrees with the selected
stack table on every intersection line `x = a`, then `Q` restricts to `R` on the
whole plane `y = b`.
-/
theorem verticalStackInterpolant_agrees_on_y_plane
    (S : Finset F) (T : F → MvPolynomial (Fin 2) F)
    (R : MvPolynomial (Fin 2) F) (r : ℕ)
    (hcard : S.card = r + 1)
    (hRdeg : R.totalDegree ≤ r)
    (b : F)
    (hagree : ∀ a ∈ S, ∀ z : F,
      MvPolynomial.eval ![a, z] R = MvPolynomial.eval ![b, z] (T a)) :
    ∀ x z : F,
      MvPolynomial.eval ![x, b, z] (verticalStackInterpolant S T) =
        MvPolynomial.eval ![x, z] R := by
  classical
  intro x z
  let qQ : Polynomial F := verticalStackFiberPolynomial S T b z
  let qR : Polynomial F := restrictToLine R (xzSliceLine (F := F) z)
  have hqQdeg : qQ.natDegree ≤ r :=
    verticalStackFiberPolynomial_natDegree_le S T b z r hcard
  have hqRdeg : qR.natDegree ≤ r :=
    (restrictToLine_natDegree_le R (xzSliceLine (F := F) z)).trans hRdeg
  have hS : r < S.card := by
    rw [hcard]
    omega
  have hqQ :
      ∀ a ∈ S, MvPolynomial.eval ![b, z] (T a) = qQ.eval a := by
    intro a ha
    exact (verticalStackFiberPolynomial_eval_of_mem S T ha b z).symm
  have hqR :
      ∀ a ∈ S, MvPolynomial.eval ![b, z] (T a) = qR.eval a := by
    intro a ha
    calc
      MvPolynomial.eval ![b, z] (T a)
          = MvPolynomial.eval ![a, z] R := (hagree a ha z).symm
      _ = qR.eval a := (restrictToLine_xzSliceLine_eval R a z).symm
  have heq : qQ = qR :=
    univariate_eq_of_agree_card_gt
      (fun a : F => MvPolynomial.eval ![b, z] (T a))
      qQ qR r hqQdeg hqRdeg S hS hqQ hqR
  calc
    MvPolynomial.eval ![x, b, z] (verticalStackInterpolant S T)
        = qQ.eval x := eval_verticalStackInterpolant_eq_verticalStackFiberPolynomial S T x b z
    _ = qR.eval x := by rw [heq]
    _ = MvPolynomial.eval ![x, z] R := restrictToLine_xzSliceLine_eval R x z

/--
Plane-restriction form of `verticalStackInterpolant_agrees_on_y_plane`: if a
table on `y = b` agrees with every selected `x = a` stack plane on their
intersection lines, then the stack interpolant restricts to that table on the
whole plane `y = b`.
-/
theorem verticalStackInterpolant_restrictsTo_yStackPlane
    (S : Finset F) (T : F → MvPolynomial (Fin 2) F)
    (R : MvPolynomial (Fin 2) F) (r : ℕ)
    (hcard : S.card = r + 1)
    (hRdeg : R.totalDegree ≤ r)
    (b : F)
    (hagree : ∀ a ∈ S, ∀ z : F,
      MvPolynomial.eval ![a, z] R = MvPolynomial.eval ![b, z] (T a)) :
    restrictsToPlane (verticalStackInterpolant S T) (yStackPlane (F := F) b) R := by
  intro st
  calc
    MvPolynomial.eval ((yStackPlane (F := F) b).pointAt st) (verticalStackInterpolant S T)
        = MvPolynomial.eval ![st 0, b, st 1] (verticalStackInterpolant S T) := by
          rw [yStackPlane_pointAt]
    _ = MvPolynomial.eval ![st 0, st 1] R :=
          verticalStackInterpolant_agrees_on_y_plane S T R r hcard hRdeg b hagree (st 0) (st 1)
    _ = MvPolynomial.eval st R := by
          have hst : ![st 0, st 1] = st := by
            funext i
            fin_cases i <;> simp
          rw [hst]

/--
Clique-consistency form of `verticalStackInterpolant_restrictsTo_yStackPlane`.
If every selected `x = a` table is consistent with the table on `y = b`, then
the stack interpolant restricts to that `y = b` table.
-/
theorem verticalStackInterpolant_restrictsTo_yStackPlane_of_planesAgreeOnInter_xStack
    (S : Finset F) (T : F → MvPolynomial (Fin 2) F)
    (R : MvPolynomial (Fin 2) F) (r : ℕ)
    (hcard : S.card = r + 1)
    (hRdeg : R.totalDegree ≤ r)
    (b : F)
    (hagree : ∀ a ∈ S,
      planesAgreeOnInter (T a) R (xStackPlane (F := F) a) (yStackPlane (F := F) b)) :
    restrictsToPlane (verticalStackInterpolant S T) (yStackPlane (F := F) b) R := by
  refine verticalStackInterpolant_restrictsTo_yStackPlane S T R r hcard hRdeg b ?_
  intro a ha z
  exact planesAgreeOnInter_xStackPlane_yStackPlane_eval (hagree a ha) z

/-! ### Affine-plane restriction polynomials for the Lemma 4 interpolation proof -/

omit [Fintype F] [DecidableEq F] in
/--
The affine-linear coordinate polynomial for an affine plane parameterization:
`(s,t) ↦ base i + s * dir1 i + t * dir2 i`.
-/
noncomputable def AffPlane.coordPoly (p : AffPlane F d) (i : Fin d) :
    MvPolynomial (Fin 2) F :=
  MvPolynomial.C (p.base i) +
    MvPolynomial.C (p.dir1 i) * MvPolynomial.X 0 +
      MvPolynomial.C (p.dir2 i) * MvPolynomial.X 1

omit [Fintype F] [DecidableEq F] in
/-- Evaluating the plane coordinate polynomial recovers the corresponding
coordinate of the plane point. -/
theorem AffPlane.eval_coordPoly (p : AffPlane F d) (st : Fin 2 → F) (i : Fin d) :
    MvPolynomial.eval st (p.coordPoly i) = p.pointAt st i := by
  simp [AffPlane.coordPoly, AffPlane.pointAt, mul_comm]

omit [Fintype F] [DecidableEq F] in
/-- Each coordinate polynomial of an affine plane has total degree at most one. -/
theorem AffPlane.coordPoly_totalDegree_le_one (p : AffPlane F d) (i : Fin d) :
    (p.coordPoly i).totalDegree ≤ 1 := by
  let p0 : MvPolynomial (Fin 2) F := MvPolynomial.C (p.base i)
  let p1 : MvPolynomial (Fin 2) F := MvPolynomial.C (p.dir1 i) * MvPolynomial.X 0
  let p2 : MvPolynomial (Fin 2) F := MvPolynomial.C (p.dir2 i) * MvPolynomial.X 1
  have h0 : p0.totalDegree ≤ 1 := by
    simp [p0]
  have h1 : p1.totalDegree ≤ 1 := by
    calc
      p1.totalDegree
          ≤ (MvPolynomial.C (p.dir1 i) : MvPolynomial (Fin 2) F).totalDegree +
              (MvPolynomial.X 0 : MvPolynomial (Fin 2) F).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
      _ ≤ 1 := by simp
  have h2 : p2.totalDegree ≤ 1 := by
    calc
      p2.totalDegree
          ≤ (MvPolynomial.C (p.dir2 i) : MvPolynomial (Fin 2) F).totalDegree +
              (MvPolynomial.X 1 : MvPolynomial (Fin 2) F).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
      _ ≤ 1 := by simp
  change (p0 + p1 + p2).totalDegree ≤ 1
  exact (MvPolynomial.totalDegree_add (p0 + p1) p2).trans
    (max_le ((MvPolynomial.totalDegree_add p0 p1).trans (max_le h0 h1)) h2)

omit [Fintype F] [DecidableEq F] in
/--
The bivariate polynomial obtained by restricting an ambient polynomial to the
affine plane parameterization.
-/
noncomputable def restrictToPlanePolynomial
    (P : MvPolynomial (Fin d) F) (p : AffPlane F d) :
    MvPolynomial (Fin 2) F :=
  MvPolynomial.aeval p.coordPoly P

omit [Fintype F] [DecidableEq F] in
/-- Evaluation of the affine-plane restriction polynomial. -/
theorem eval_restrictToPlanePolynomial
    (P : MvPolynomial (Fin d) F) (p : AffPlane F d) (st : Fin 2 → F) :
    MvPolynomial.eval st (restrictToPlanePolynomial P p) =
      MvPolynomial.eval (p.pointAt st) P := by
  change MvPolynomial.aeval st (MvPolynomial.aeval p.coordPoly P) =
    MvPolynomial.aeval (p.pointAt st) P
  rw [MvPolynomial.comp_aeval_apply]
  apply congrArg (fun x : Fin d → F => MvPolynomial.aeval x P)
  funext i
  exact p.eval_coordPoly st i

omit [Fintype F] [DecidableEq F] in
/--
Restricting to an affine plane does not increase total degree.
-/
theorem restrictToPlanePolynomial_totalDegree_le
    (P : MvPolynomial (Fin d) F) (p : AffPlane F d) :
    (restrictToPlanePolynomial P p).totalDegree ≤ P.totalDegree := by
  exact PCP.MRLowDegree.totalDegree_aeval_le_of_totalDegree_le_one p.coordPoly
    p.coordPoly_totalDegree_le_one P

omit [Fintype F] [DecidableEq F] in
/--
Map a coordinate line in a plane chart to the corresponding ambient affine line.
-/
def AffPlane.coordLine (p : AffPlane F d) (ℓ : AffLine F 2) : AffLine F d where
  base := p.pointAt ℓ.base
  dir := fun i => ℓ.dir 0 * p.dir1 i + ℓ.dir 1 * p.dir2 i

omit [Fintype F] [DecidableEq F] in
/-- Points on a mapped coordinate line are exactly the plane points over the
coordinate-line parameter. -/
theorem AffPlane.coordLine_pointAt (p : AffPlane F d) (ℓ : AffLine F 2) (t : F) :
    (p.coordLine ℓ).pointAt t = p.pointAt (ℓ.pointAt t) := by
  funext i
  simp [AffPlane.coordLine, AffLine.pointAt, AffPlane.pointAt]
  ring

omit [Fintype F] [DecidableEq F] in
/--
The coordinate polynomial of the mapped ambient line is the coordinate-line
substitution of the plane coordinate polynomial.
-/
theorem AffPlane.coordLine_coordPoly
    (p : AffPlane F d) (ℓ : AffLine F 2) (i : Fin d) :
    (p.coordLine ℓ).coordPoly i =
      MvPolynomial.aeval ℓ.coordPoly (p.coordPoly i) := by
  simp [AffPlane.coordLine, AffLine.coordPoly, AffPlane.coordPoly, AffPlane.pointAt]
  ring

omit [Fintype F] [DecidableEq F] in
/--
Line restriction commutes with affine-plane restriction.
-/
theorem restrictToLine_restrictToPlanePolynomial
    (P : MvPolynomial (Fin d) F) (p : AffPlane F d) (ℓ : AffLine F 2) :
    restrictToLine (restrictToPlanePolynomial P p) ℓ =
      restrictToLine P (p.coordLine ℓ) := by
  unfold restrictToLine restrictToPlanePolynomial
  rw [MvPolynomial.comp_aeval_apply]
  have hcoord :
      (fun i : Fin d => MvPolynomial.aeval ℓ.coordPoly (p.coordPoly i)) =
        (p.coordLine ℓ).coordPoly := by
    funext i
    exact (p.coordLine_coordPoly ℓ i).symm
  rw [hcoord]

omit [Fintype F] [DecidableEq F] in
/--
Evaluating `P` on the ambient line induced by a coordinate line in `p` is the
same as evaluating `P` at the corresponding point of `p`.
-/
theorem restrictToLine_coordLine_eval
    (P : MvPolynomial (Fin d) F) (p : AffPlane F d) (ℓ : AffLine F 2) (t : F) :
    (restrictToLine P (p.coordLine ℓ)).eval t =
      MvPolynomial.eval (p.pointAt (ℓ.pointAt t)) P := by
  rw [restrictToLine_eval, AffPlane.coordLine_pointAt]

omit [Fintype F] [DecidableEq F] in
/--
A pointwise plane restriction gives pointwise agreement on every coordinate line
inside that plane.
-/
theorem restrictToLine_coordLine_eval_eq_of_restrictsToPlane
    {P : MvPolynomial (Fin d) F} {p : AffPlane F d} {R : MvPolynomial (Fin 2) F}
    (hrest : restrictsToPlane P p R) (ℓ : AffLine F 2) (t : F) :
    (restrictToLine P (p.coordLine ℓ)).eval t = (restrictToLine R ℓ).eval t := by
  calc
    (restrictToLine P (p.coordLine ℓ)).eval t
        = MvPolynomial.eval (p.pointAt (ℓ.pointAt t)) P :=
          restrictToLine_coordLine_eval P p ℓ t
    _ = MvPolynomial.eval (ℓ.pointAt t) R := hrest (ℓ.pointAt t)
    _ = (restrictToLine R ℓ).eval t := (restrictToLine_eval R ℓ t).symm

omit [Fintype F] [DecidableEq F] in
/--
If a global polynomial restricts to one plane and that table is consistent with
a second plane along aligned coordinate lines, then the global polynomial agrees
with the second table on the aligned line.
-/
theorem eval_eq_on_aligned_coordLine_of_restrictsToPlane_of_planesAgreeOnInter
    {P : MvPolynomial (Fin d) F} {p q : AffPlane F d}
    {Rp Rq : MvPolynomial (Fin 2) F}
    (hrest : restrictsToPlane P p Rp)
    (hagree : planesAgreeOnInter Rp Rq p q)
    (ℓp ℓq : AffLine F 2)
    (halign : ∀ t : F, p.pointAt (ℓp.pointAt t) = q.pointAt (ℓq.pointAt t))
    (t : F) :
    MvPolynomial.eval (q.pointAt (ℓq.pointAt t)) P =
      MvPolynomial.eval (ℓq.pointAt t) Rq := by
  calc
    MvPolynomial.eval (q.pointAt (ℓq.pointAt t)) P
        = MvPolynomial.eval (p.pointAt (ℓp.pointAt t)) P := by
          rw [halign t]
    _ = MvPolynomial.eval (ℓp.pointAt t) Rp := hrest (ℓp.pointAt t)
    _ = MvPolynomial.eval (ℓq.pointAt t) Rq :=
          hagree (p.pointAt (ℓp.pointAt t)) (ℓp.pointAt t) (ℓq.pointAt t) rfl
            (halign t).symm

omit [DecidableEq F] in
/--
Polynomial form of the aligned-line agreement: under a finite-field degree window,
the induced line restriction of the global polynomial on the second plane equals
the second table's line restriction.
-/
theorem restrictToLine_coordLine_eq_of_restrictsToPlane_of_planesAgreeOnInter
    (P : MvPolynomial (Fin d) F) {p q : AffPlane F d}
    {Rp Rq : MvPolynomial (Fin 2) F}
    (hrest : restrictsToPlane P p Rp)
    (hagree : planesAgreeOnInter Rp Rq p q)
    (ℓp ℓq : AffLine F 2)
    (halign : ∀ t : F, p.pointAt (ℓp.pointAt t) = q.pointAt (ℓq.pointAt t))
    {n : ℕ}
    (hP : P.totalDegree ≤ n) (hRq : Rq.totalDegree ≤ n)
    (hn : n < Fintype.card F) :
    restrictToLine P (q.coordLine ℓq) = restrictToLine Rq ℓq := by
  classical
  refine univariate_eq_of_agree_card_gt
    (fun t : F => (restrictToLine P (q.coordLine ℓq)).eval t)
    (restrictToLine P (q.coordLine ℓq)) (restrictToLine Rq ℓq) n
    ((restrictToLine_natDegree_le P (q.coordLine ℓq)).trans hP)
    ((restrictToLine_natDegree_le Rq ℓq).trans hRq)
    (Finset.univ : Finset F) ?_ ?_ ?_
  · simpa using hn
  · intro t _ht
    rfl
  · intro t _ht
    calc
      (restrictToLine P (q.coordLine ℓq)).eval t
          = MvPolynomial.eval (q.pointAt (ℓq.pointAt t)) P :=
            restrictToLine_coordLine_eval P q ℓq t
      _ = MvPolynomial.eval (ℓq.pointAt t) Rq :=
            eval_eq_on_aligned_coordLine_of_restrictsToPlane_of_planesAgreeOnInter
              hrest hagree ℓp ℓq halign t
      _ = (restrictToLine Rq ℓq).eval t := (restrictToLine_eval Rq ℓq t).symm

/--
If the ambient polynomial and the table have degree at most `n < |F|`, a
pointwise plane restriction identifies the two induced univariate line
restrictions as polynomials.
-/
theorem restrictToLine_coordLine_eq_of_restrictsToPlane_of_totalDegree_le
    (P : MvPolynomial (Fin d) F) (p : AffPlane F d) (R : MvPolynomial (Fin 2) F)
    (ℓ : AffLine F 2) {n : ℕ}
    (hrest : restrictsToPlane P p R) (hP : P.totalDegree ≤ n) (hR : R.totalDegree ≤ n)
    (hn : n < Fintype.card F) :
    restrictToLine P (p.coordLine ℓ) = restrictToLine R ℓ := by
  classical
  refine univariate_eq_of_agree_card_gt
    (fun t : F => (restrictToLine P (p.coordLine ℓ)).eval t)
    (restrictToLine P (p.coordLine ℓ)) (restrictToLine R ℓ) n
    ((restrictToLine_natDegree_le P (p.coordLine ℓ)).trans hP)
    ((restrictToLine_natDegree_le R ℓ).trans hR)
    (Finset.univ : Finset F) ?_ ?_ ?_
  · simpa using hn
  · intro t _ht
    rfl
  · intro t _ht
    exact restrictToLine_coordLine_eval_eq_of_restrictsToPlane hrest ℓ t

omit [Fintype F] [DecidableEq F] in
/--
If the plane restriction of `P` has total degree `≤ r`, then every coordinate
line inside that plane restricts `P` to a univariate polynomial of degree `≤ r`.
-/
theorem restrictToLine_coordLine_natDegree_le_of_restrictToPlanePolynomial_totalDegree_le
    (P : MvPolynomial (Fin d) F) (p : AffPlane F d) (ℓ : AffLine F 2) {r : ℕ}
    (hdeg : (restrictToPlanePolynomial P p).totalDegree ≤ r) :
    (restrictToLine P (p.coordLine ℓ)).natDegree ≤ r := by
  rw [← restrictToLine_restrictToPlanePolynomial P p ℓ]
  exact (restrictToLine_natDegree_le (restrictToPlanePolynomial P p) ℓ).trans hdeg

omit [Fintype F] [DecidableEq F] in
/-- Polynomial equality of a plane restriction implies the pointwise restriction
predicate `restrictsToPlane`. -/
theorem restrictsToPlane_of_restrictToPlanePolynomial_eq
    (P : MvPolynomial (Fin d) F) (p : AffPlane F d)
    (R : MvPolynomial (Fin 2) F)
    (h : restrictToPlanePolynomial P p = R) :
    restrictsToPlane P p R := by
  intro st
  rw [← eval_restrictToPlanePolynomial P p st, h]

/--
Recharting preserves plane-intersection agreement.  If ambient polynomials
realize the two original chart tables, and the new charts have the same point
sets as the originals, then the restrictions of those ambient polynomials to
the new charts agree on the same geometric intersection.
-/
theorem planesAgreeOnInter_restrictToPlanePolynomial_of_restrictsToPlane
    {P Q : MvPolynomial (Fin d) F} {p q p' q' : AffPlane F d}
    {Rp Rq : MvPolynomial (Fin 2) F}
    (hP : restrictsToPlane P p Rp)
    (hQ : restrictsToPlane Q q Rq)
    (hagree : planesAgreeOnInter Rp Rq p q)
    (hp' : p'.points = p.points)
    (hq' : q'.points = q.points) :
    planesAgreeOnInter
      (restrictToPlanePolynomial P p') (restrictToPlanePolynomial Q q') p' q' := by
  intro x st su hst hsu
  have hx_p' : x ∈ p'.points := by
    rw [← hst]
    exact (AffPlane.mem_points p' (p'.pointAt st)).mpr ⟨st, rfl⟩
  have hx_q' : x ∈ q'.points := by
    rw [← hsu]
    exact (AffPlane.mem_points q' (q'.pointAt su)).mpr ⟨su, rfl⟩
  have hx_p : x ∈ p.points := by
    simpa [hp'] using hx_p'
  have hx_q : x ∈ q.points := by
    simpa [hq'] using hx_q'
  rcases (AffPlane.mem_points p x).mp hx_p with ⟨stp, hstp⟩
  rcases (AffPlane.mem_points q x).mp hx_q with ⟨suq, hsuq⟩
  calc
    MvPolynomial.eval st (restrictToPlanePolynomial P p')
        = MvPolynomial.eval (p'.pointAt st) P :=
          eval_restrictToPlanePolynomial P p' st
    _ = MvPolynomial.eval x P := by rw [hst]
    _ = MvPolynomial.eval (p.pointAt stp) P := by rw [hstp]
    _ = MvPolynomial.eval stp Rp := hP stp
    _ = MvPolynomial.eval suq Rq := hagree x stp suq hstp hsuq
    _ = MvPolynomial.eval (q.pointAt suq) Q := (hQ suq).symm
    _ = MvPolynomial.eval x Q := by rw [hsuq]
    _ = MvPolynomial.eval (q'.pointAt su) Q := by rw [hsu]
    _ = MvPolynomial.eval su (restrictToPlanePolynomial Q q') :=
          (eval_restrictToPlanePolynomial Q q' su).symm

/--
Convert a restriction proved in a normalized chart back to the originally
chosen chart.  The normalized table is the restriction of the same ambient
extension used to realize the chosen chart table.
-/
theorem restrictsToPlane_of_restrictsToPlane_rechart
    {P G : MvPolynomial (Fin d) F} {p p' : AffPlane F d}
    {R : MvPolynomial (Fin 2) F}
    (hP : restrictsToPlane P p' (restrictToPlanePolynomial G p'))
    (hG : restrictsToPlane G p R)
    (hpoints : p'.points = p.points) :
    restrictsToPlane P p R := by
  intro st
  have hx_p : p.pointAt st ∈ p.points :=
    (AffPlane.mem_points p (p.pointAt st)).mpr ⟨st, rfl⟩
  have hx_p' : p.pointAt st ∈ p'.points := by
    rw [hpoints]
    exact hx_p
  rcases (AffPlane.mem_points p' (p.pointAt st)).mp hx_p' with ⟨st', hst'⟩
  calc
    MvPolynomial.eval (p.pointAt st) P
        = MvPolynomial.eval (p'.pointAt st') P := by rw [hst']
    _ = MvPolynomial.eval st' (restrictToPlanePolynomial G p') := hP st'
    _ = MvPolynomial.eval (p'.pointAt st') G :=
          eval_restrictToPlanePolynomial G p' st'
    _ = MvPolynomial.eval (p.pointAt st) G := by rw [hst']
    _ = MvPolynomial.eval st R := hG st

/--
If an ambient polynomial and a bivariate table agree on more vertical lines than
their degree bound after restricting to a plane chart, then the restricted
polynomial equals the table polynomial.

This is the normalized "many parallel lines inside a clique plane" algebraic
step from the TIFR proof of RS97 Lemma 4.  Callers choose plane coordinates in which
the relevant intersection lines are `s = a`.
-/
theorem restrictToPlanePolynomial_eq_of_agree_on_many_vertical_lines
    (P : MvPolynomial (Fin d) F) (p : AffPlane F d)
    (R : MvPolynomial (Fin 2) F) {n : ℕ}
    (hP : P.totalDegree ≤ n) (hR : R.totalDegree ≤ n)
    (S : Finset F) (hS : n < S.card)
    (hagree : ∀ a ∈ S, ∀ t : F,
      MvPolynomial.eval (p.pointAt ![a, t]) P =
        MvPolynomial.eval ![a, t] R) :
    restrictToPlanePolynomial P p = R := by
  classical
  refine bivar_eq_of_agree_on_many_vertical_lines
    (P := restrictToPlanePolynomial P p) (Q := R)
    ((restrictToPlanePolynomial_totalDegree_le P p).trans hP) hR S hS ?_
  intro a ha t
  calc
    MvPolynomial.eval ![a, t] (restrictToPlanePolynomial P p)
        = MvPolynomial.eval (p.pointAt ![a, t]) P :=
          eval_restrictToPlanePolynomial P p ![a, t]
    _ = MvPolynomial.eval ![a, t] R := hagree a ha t

/--
Pointwise restriction form of
`restrictToPlanePolynomial_eq_of_agree_on_many_vertical_lines`.
-/
theorem restrictsToPlane_of_agree_on_many_vertical_lines
    (P : MvPolynomial (Fin d) F) (p : AffPlane F d)
    (R : MvPolynomial (Fin 2) F) {n : ℕ}
    (hP : P.totalDegree ≤ n) (hR : R.totalDegree ≤ n)
    (S : Finset F) (hS : n < S.card)
    (hagree : ∀ a ∈ S, ∀ t : F,
      MvPolynomial.eval (p.pointAt ![a, t]) P =
        MvPolynomial.eval ![a, t] R) :
    restrictsToPlane P p R :=
  restrictsToPlane_of_restrictToPlanePolynomial_eq P p R
    (restrictToPlanePolynomial_eq_of_agree_on_many_vertical_lines
      P p R hP hR S hS hagree)

/--
Propagation from selected normalized `y = b` stack planes to a target plane.

If `P` already restricts to the selected `y = b` tables, those selected tables
are pairwise-consistent with a target table `R`, and the target plane has
coordinates in which the selected intersections are the vertical lines
`s = b`, then `P` restricts to `R` on the whole target plane.
-/
theorem restrictsToPlane_of_restrictsTo_yStackPlanes
    (P : MvPolynomial (Fin 3) F)
    (Sy : Finset F) (Ty : F → MvPolynomial (Fin 2) F)
    (p : AffPlane F 3) (R : MvPolynomial (Fin 2) F) {n : ℕ}
    (hP : P.totalDegree ≤ n) (hR : R.totalDegree ≤ n)
    (hSy : n < Sy.card)
    (hPy : ∀ b ∈ Sy, restrictsToPlane P (yStackPlane (F := F) b) (Ty b))
    (hinter : ∀ b ∈ Sy, planesAgreeOnInter (Ty b) R (yStackPlane (F := F) b) p)
    (coord : F → F → Fin 2 → F)
    (hcoord : ∀ b ∈ Sy, ∀ t : F,
      (yStackPlane (F := F) b).pointAt (coord b t) = p.pointAt ![b, t]) :
    restrictsToPlane P p R := by
  refine restrictsToPlane_of_agree_on_many_vertical_lines P p R hP hR Sy hSy ?_
  intro b hb t
  calc
    MvPolynomial.eval (p.pointAt ![b, t]) P
        = MvPolynomial.eval ((yStackPlane (F := F) b).pointAt (coord b t)) P := by
          rw [hcoord b hb t]
    _ = MvPolynomial.eval (coord b t) (Ty b) := hPy b hb (coord b t)
    _ = MvPolynomial.eval ![b, t] R :=
          hinter b hb (p.pointAt ![b, t]) (coord b t) ![b, t]
            (hcoord b hb t) rfl

/--
Same propagation as `restrictsToPlane_of_restrictsTo_yStackPlanes`, specialized
to the usual normalized target coordinates where `p.pointAt ![b,t]` has second
ambient coordinate `b`.
-/
theorem restrictsToPlane_of_restrictsTo_yStackPlanes_project
    (P : MvPolynomial (Fin 3) F)
    (Sy : Finset F) (Ty : F → MvPolynomial (Fin 2) F)
    (p : AffPlane F 3) (R : MvPolynomial (Fin 2) F) {n : ℕ}
    (hP : P.totalDegree ≤ n) (hR : R.totalDegree ≤ n)
    (hSy : n < Sy.card)
    (hPy : ∀ b ∈ Sy, restrictsToPlane P (yStackPlane (F := F) b) (Ty b))
    (hinter : ∀ b ∈ Sy, planesAgreeOnInter (Ty b) R (yStackPlane (F := F) b) p)
    (hcoord1 : ∀ b ∈ Sy, ∀ t : F, (p.pointAt ![b, t]) 1 = b) :
    restrictsToPlane P p R := by
  refine restrictsToPlane_of_restrictsTo_yStackPlanes
    P Sy Ty p R hP hR hSy hPy hinter
    (fun b t => ![(p.pointAt ![b, t]) 0, (p.pointAt ![b, t]) 2]) ?_
  intro b hb t
  exact yStackPlane_pointAt_project_of_coord1_eq b (hcoord1 b hb t)

/--
Normalized non-`y`-parallel propagation for the TIFR Lemma 4 construction.

The selected `x = a` stack builds the interpolant.  Consistency with selected
`y = b` planes first proves that the interpolant restricts to those selected
`y` tables; consistency of those selected `y` tables with the target table then
propagates agreement to the whole target plane, provided the target coordinates
make the intersections with `y = b` the vertical chart lines `s = b`.
-/
theorem verticalStackInterpolant_restrictsToPlane_of_yStack_intersections_project
    (Sx Sy : Finset F)
    (Tx Ty : F → MvPolynomial (Fin 2) F)
    (p : AffPlane F 3) (R : MvPolynomial (Fin 2) F) (r : ℕ)
    (hXcard : Sx.card = r + 1)
    (hTxdeg : ∀ a ∈ Sx, (Tx a).totalDegree ≤ r)
    (hTydeg : ∀ b ∈ Sy, (Ty b).totalDegree ≤ r)
    (hSy : 2 * r < Sy.card)
    (hRdeg : R.totalDegree ≤ r)
    (hxy : ∀ a ∈ Sx, ∀ b ∈ Sy,
      planesAgreeOnInter (Tx a) (Ty b)
        (xStackPlane (F := F) a) (yStackPlane (F := F) b))
    (hytarget : ∀ b ∈ Sy,
      planesAgreeOnInter (Ty b) R (yStackPlane (F := F) b) p)
    (hcoord1 : ∀ b ∈ Sy, ∀ t : F, (p.pointAt ![b, t]) 1 = b) :
    restrictsToPlane (verticalStackInterpolant Sx Tx) p R := by
  refine restrictsToPlane_of_restrictsTo_yStackPlanes_project
    (verticalStackInterpolant Sx Tx) Sy Ty p R
    (verticalStackInterpolant_totalDegree_le_two_mul Sx Tx r hXcard hTxdeg)
    ?_ hSy ?_ hytarget hcoord1
  · exact hRdeg.trans (by omega)
  · intro b hb
    exact verticalStackInterpolant_restrictsTo_yStackPlane_of_planesAgreeOnInter_xStack
      Sx Tx (Ty b) r hXcard (hTydeg b hb) b (fun a ha => hxy a ha b hb)

/--
Polynomial equality form of the non-`y`-parallel normalized clique-plane step:
after constructing a degree-`≤ 2r` stack interpolant, agreement with a table on
more than `2r` parallel lines in a plane chart forces equality of the whole
restricted bivariate polynomial.
-/
theorem verticalStackInterpolant_restrictToPlanePolynomial_eq_of_many_vertical_lines
    (Sx : Finset F) (T : F → MvPolynomial (Fin 2) F)
    (p : AffPlane F 3) (R : MvPolynomial (Fin 2) F) (r : ℕ)
    (hXcard : Sx.card = r + 1)
    (hTdeg : ∀ a ∈ Sx, (T a).totalDegree ≤ r)
    (hRdeg : R.totalDegree ≤ r)
    (L : Finset F) (hL : 2 * r < L.card)
    (hagree : ∀ b ∈ L, ∀ t : F,
      MvPolynomial.eval (p.pointAt ![b, t]) (verticalStackInterpolant Sx T) =
        MvPolynomial.eval ![b, t] R) :
    restrictToPlanePolynomial (verticalStackInterpolant Sx T) p = R := by
  refine restrictToPlanePolynomial_eq_of_agree_on_many_vertical_lines
    (verticalStackInterpolant Sx T) p R
    (verticalStackInterpolant_totalDegree_le_two_mul Sx T r hXcard hTdeg)
    ?_ L hL hagree
  exact hRdeg.trans (by omega)

/--
Pointwise restriction form of
`verticalStackInterpolant_restrictToPlanePolynomial_eq_of_many_vertical_lines`.
-/
theorem verticalStackInterpolant_restrictsToPlane_of_many_vertical_lines
    (Sx : Finset F) (T : F → MvPolynomial (Fin 2) F)
    (p : AffPlane F 3) (R : MvPolynomial (Fin 2) F) (r : ℕ)
    (hXcard : Sx.card = r + 1)
    (hTdeg : ∀ a ∈ Sx, (T a).totalDegree ≤ r)
    (hRdeg : R.totalDegree ≤ r)
    (L : Finset F) (hL : 2 * r < L.card)
    (hagree : ∀ b ∈ L, ∀ t : F,
      MvPolynomial.eval (p.pointAt ![b, t]) (verticalStackInterpolant Sx T) =
        MvPolynomial.eval ![b, t] R) :
    restrictsToPlane (verticalStackInterpolant Sx T) p R :=
  restrictsToPlane_of_restrictToPlanePolynomial_eq (verticalStackInterpolant Sx T) p R
    (verticalStackInterpolant_restrictToPlanePolynomial_eq_of_many_vertical_lines
      Sx T p R r hXcard hTdeg hRdeg L hL hagree)

/--
Raw normalized clique interpolation, before the final degree reduction.

From `r+1` selected `x = a` stack planes and more than `2r` selected
`y = b` stack planes, pairwise clique consistency propagates the Lagrange
interpolant to every target plane whose chart coordinates make the selected
`y`-stack intersections the vertical chart lines `s = b`.
-/
theorem exists_twoR_interpolant_of_normalized_raw_clique
    (Sx Sy : Finset F)
    (Tx Ty : F → MvPolynomial (Fin 2) F)
    (Y : Finset (AffPlane F 3))
    (T : AffPlane F 3 → MvPolynomial (Fin 2) F) (r : ℕ)
    (hXcard : Sx.card = r + 1)
    (hSy : 2 * r < Sy.card)
    (hTxdeg : ∀ a ∈ Sx, (Tx a).totalDegree ≤ r)
    (hTydeg : ∀ b ∈ Sy, (Ty b).totalDegree ≤ r)
    (hTdeg : ∀ p ∈ Y, (T p).totalDegree ≤ r)
    (hxy : ∀ a ∈ Sx, ∀ b ∈ Sy,
      planesAgreeOnInter (Tx a) (Ty b)
        (xStackPlane (F := F) a) (yStackPlane (F := F) b))
    (hyY : ∀ b ∈ Sy, ∀ p ∈ Y,
      planesAgreeOnInter (Ty b) (T p) (yStackPlane (F := F) b) p)
    (hcoordY : ∀ p ∈ Y, ∀ b ∈ Sy, ∀ t : F, (p.pointAt ![b, t]) 1 = b) :
    ∃ Q : MvPolynomial (Fin 3) F,
      Q.totalDegree ≤ 2 * r ∧ ∀ p ∈ Y, restrictsToPlane Q p (T p) := by
  refine ⟨verticalStackInterpolant Sx Tx, ?_, ?_⟩
  · exact verticalStackInterpolant_totalDegree_le_two_mul Sx Tx r hXcard hTxdeg
  · intro p hp
    exact verticalStackInterpolant_restrictsToPlane_of_yStack_intersections_project
      Sx Sy Tx Ty p (T p) r hXcard hTxdeg hTydeg hSy (hTdeg p hp)
      (fun a ha b hb => hxy a ha b hb)
      (fun b hb => hyY b hb p hp)
      (fun b hb t => hcoordY p hp b hb t)

end LineRestrictions

end

end
end PCP.RazSafra
