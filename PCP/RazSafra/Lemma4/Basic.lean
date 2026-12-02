import PCP.Polynomial.SchwartzZippel
import PCP.RazSafra.Claim3
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Raz–Safra 1997 — Lemma 4 (Interpolation): uniqueness and algebraic lemmas

RS97 (Raz–Safra, "A Sub-Constant Error-Probability Low-Degree Test") **Lemma 4** states that a
sufficiently large pairwise-consistent clique of planes determines a *unique* global low-degree
polynomial whose restriction to each plane in the clique matches the table value. The argument
has two parts:

* **Uniqueness** (proved here): two `d`-variate polynomials of total degree `≤ r` that agree on
  *more than* an `r/|F|` fraction of `F^d` are identical. This is the multivariate
  Schwartz–Zippel bound applied to the difference polynomial (`mv_eq_of_agree_prob_gt`).

* **Existence**: glue the per-plane bivariate polynomials across the clique into a single
  global polynomial. In this file it is stated in an abstract plane model, with the
  interpolation step as a hypothesis (`largeClique_global_polynomial_of_interpolant`).

The file also proves the bivariate fact used in the existence proof: a polynomial of total
degree `≤ n` vanishing on more than `n` parallel lines is zero
(`bivar_eq_zero_of_vanishes_on_many_vertical_lines`). The existence argument in `F^d` is in
the other `PCP.RazSafra.Lemma4` modules.
-/

namespace PCP.RazSafra
section

open scoped BigOperators
open Probability (eventProb)

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {d : ℕ}

/-! ### Multivariate agreement probability and uniqueness -/

open Probability
open Classical in
/--
**Multivariate agreement probability.**  The fraction of points of `F^d` at
which the two `d`-variate polynomials `P` and `Q` take equal values.
-/
def mvAgreementProb (P Q : MvPolynomial (Fin d) F) : ℝ :=
  eventProb (fun x : Fin d → F => MvPolynomial.eval x P = MvPolynomial.eval x Q)

/--
**Distinct low-degree polynomials agree on at most an `r/|F|` fraction.**

Multivariate Schwartz–Zippel rigidity: if `P ≠ Q` and both have total degree
`≤ r`, then they agree on at most an `r/|F|` fraction of `F^d`.  (The difference
`P - Q` is a nonzero polynomial of total degree `≤ r`, so it vanishes on at most
that fraction.)
-/
theorem mv_distinct_agree_prob_le
    (P Q : MvPolynomial (Fin d) F) (r : ℕ)
    (hP : P.totalDegree ≤ r) (hQ : Q.totalDegree ≤ r) (hne : P ≠ Q) :
    mvAgreementProb P Q ≤ (r : ℝ) / (Fintype.card F : ℝ) := by
  have hsub_ne : P - Q ≠ 0 := sub_ne_zero.mpr hne
  -- Rewrite agreement as vanishing of the difference.
  have hev : (fun x : Fin d → F => MvPolynomial.eval x P = MvPolynomial.eval x Q)
      = (fun x : Fin d → F => MvPolynomial.eval x (P - Q) = 0) := by
    funext x
    simp only [map_sub, sub_eq_zero]
  unfold mvAgreementProb
  rw [hev]
  -- Apply the multivariate Schwartz–Zippel bound, then bound the degree by `r`.
  have hroot := PCP.mvPolynomial_zero_eventProb_le_totalDegree_div_card (P - Q) hsub_ne
  have hdeg : ((P - Q).totalDegree : ℝ) ≤ (r : ℝ) := by
    have : (P - Q).totalDegree ≤ r :=
      le_trans (MvPolynomial.totalDegree_sub P Q) (max_le hP hQ)
    exact_mod_cast this
  refine le_trans hroot ?_
  exact div_le_div_of_nonneg_right hdeg (Nat.cast_nonneg _)

/--
**Uniqueness of low-degree interpolants.**

If two `d`-variate polynomials of total degree `≤ r` agree on *more than* an
`r/|F|` fraction of `F^d`, they are equal.  This is the contrapositive of
`mv_distinct_agree_prob_le` and is the rigidity statement underlying RS97
Lemma 4: a clique large enough to pin down agreement above the Schwartz–Zippel
threshold determines its global polynomial uniquely.
-/
theorem mv_eq_of_agree_prob_gt
    (P Q : MvPolynomial (Fin d) F) (r : ℕ)
    (hP : P.totalDegree ≤ r) (hQ : Q.totalDegree ≤ r)
    (hgt : (r : ℝ) / (Fintype.card F : ℝ) < mvAgreementProb P Q) :
    P = Q := by
  by_contra hne
  exact absurd (mv_distinct_agree_prob_le P Q r hP hQ hne) (not_le.mpr hgt)

/-! ### Algebraic lemmas for the large-clique interpolation proof

These follow the proof of RS97 Lemma 4 in Prahladh Harsha's TIFR lecture notes (Lecture 8). -/

omit [Field F] [Fintype F] [DecidableEq F] in
/-- The two coordinates of `Fin 2 → F`, packaged as a product equivalence. -/
def finTwoFunEquivProd (F : Type*) : (Fin 2 → F) ≃ F × F where
  toFun x := (x 0, x 1)
  invFun p := ![p.1, p.2]
  left_inv := by
    intro x
    funext i
    fin_cases i <;> simp
  right_inv := by
    intro p
    ext <;> simp

omit [Field F] [DecidableEq F] in
lemma eventProb_prod_left {α β : Type*} [Fintype α] [Fintype β] [Nonempty β]
    (Q : α → Prop) :
    eventProb (fun p : α × β => Q p.1) = eventProb Q := by
  classical
  unfold eventProb Probability.avg
  rw [Fintype.card_prod, Fintype.sum_prod_type]
  have hβ : (0 : ℝ) < (Fintype.card β : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hsum : ∀ a : α, (∑ _b : β, (if Q a then (1 : ℝ) else 0)) =
      (Fintype.card β : ℝ) * (if Q a then (1 : ℝ) else 0) := by
    intro a
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp_rw [hsum]
  rw [← Finset.mul_sum, Nat.cast_mul,
    mul_comm (Fintype.card α : ℝ) (Fintype.card β : ℝ),
    mul_div_mul_left _ _ (ne_of_gt hβ)]

omit [Field F] [DecidableEq F] in
/--
The probability that the first coordinate of a random point of `F²` lies in
`S` is `|S| / |F|`.
-/
lemma eventProb_finTwo_coord0_mem [Nonempty F] (S : Finset F) :
    eventProb (fun x : Fin 2 → F => x 0 ∈ S) =
      (S.card : ℝ) / (Fintype.card F : ℝ) := by
  classical
  rw [Probability.eventProb_equiv (finTwoFunEquivProd F)
    (fun x : Fin 2 → F => x 0 ∈ S) (fun p : F × F => p.1 ∈ S)]
  · rw [eventProb_prod_left]
    exact Probability.eventProb_mem_finset S
  · intro x
    simp [finTwoFunEquivProd]

omit [DecidableEq F] in
/--
If a bivariate polynomial vanishes on every point of the vertical strip
`S × F`, then that strip lower-bounds its zero probability.
-/
lemma verticalStrip_zero_eventProb_lower_bound [Nonempty F]
    (S : Finset F) (P : MvPolynomial (Fin 2) F)
    (hvanish : ∀ a ∈ S, ∀ t : F, MvPolynomial.eval ![a, t] P = 0) :
    (S.card : ℝ) / (Fintype.card F : ℝ) ≤
      eventProb (fun x : Fin 2 → F => MvPolynomial.eval x P = 0) := by
  classical
  rw [← eventProb_finTwo_coord0_mem S]
  refine Probability.eventProb_mono ?_
  intro x hx
  have hline := hvanish (x 0) hx (x 1)
  have hvec : ![x 0, x 1] = x := by
    funext i
    fin_cases i <;> simp
  simpa [hvec] using hline

/--
**Vanishing on many parallel lines.**

This is the line-counting step in the proof of RS97 Lemma 4 in Prahladh Harsha's TIFR lecture
notes (Lecture 8,
`https://www.tcs.tifr.res.in/~prahladh/teaching/2009-10/limits/lectures/lec08.pdf`):
a nonzero bivariate polynomial of total degree at most `n` cannot vanish on
more than `n` distinct parallel affine lines. In normalized coordinates, the
lines are the vertical lines `x = a`, `a ∈ S`.
-/
theorem bivar_eq_zero_of_vanishes_on_many_vertical_lines
    {P : MvPolynomial (Fin 2) F} {n : ℕ} (hdeg : P.totalDegree ≤ n)
    (S : Finset F) (hS : n < S.card)
    (hvanish : ∀ a ∈ S, ∀ t : F, MvPolynomial.eval ![a, t] P = 0) :
    P = 0 := by
  classical
  by_contra hne
  have hzeroLower :=
    verticalStrip_zero_eventProb_lower_bound S P hvanish
  have hzeroUpper :=
    PCP.mvPolynomial_zero_eventProb_le_totalDegree_div_card (p := P) hne
  have hdegR : (P.totalDegree : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast hdeg
  have hSR : (n : ℝ) < (S.card : ℝ) := by
    exact_mod_cast hS
  have hcard_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := F)
  have hstrict :
      (n : ℝ) / (Fintype.card F : ℝ) <
        (S.card : ℝ) / (Fintype.card F : ℝ) :=
    div_lt_div_of_pos_right hSR hcard_pos
  have hle :
      (S.card : ℝ) / (Fintype.card F : ℝ) ≤
        (P.totalDegree : ℝ) / (Fintype.card F : ℝ) :=
    hzeroLower.trans hzeroUpper
  have hdegDiv :
      (P.totalDegree : ℝ) / (Fintype.card F : ℝ) ≤
        (n : ℝ) / (Fintype.card F : ℝ) :=
    div_le_div_of_nonneg_right hdegR (le_of_lt hcard_pos)
  linarith

/--
Equality form of `bivar_eq_zero_of_vanishes_on_many_vertical_lines`.

If two bivariate polynomials of total degree at most `n` agree on more than `n`
vertical lines, they are equal. In the lecture-note proof of RS97 Lemma 4 this extends
agreement from many intersection lines to a whole clique plane.
-/
theorem bivar_eq_of_agree_on_many_vertical_lines
    {P Q : MvPolynomial (Fin 2) F} {n : ℕ}
    (hP : P.totalDegree ≤ n) (hQ : Q.totalDegree ≤ n)
    (S : Finset F) (hS : n < S.card)
    (hagree : ∀ a ∈ S, ∀ t : F,
      MvPolynomial.eval ![a, t] P = MvPolynomial.eval ![a, t] Q) :
    P = Q := by
  classical
  have hzero :
      P - Q = 0 := by
    refine bivar_eq_zero_of_vanishes_on_many_vertical_lines
      (P := P - Q) ?_ S hS ?_
    · exact le_trans (MvPolynomial.totalDegree_sub P Q) (max_le hP hQ)
    · intro a ha t
      simp [hagree a ha t]
  exact sub_eq_zero.mp hzero

/-! ### Gluing / existence: from a large pairwise-consistent clique to a global polynomial

The *existence* half of RS97 Lemma 4 in an abstract plane model. A "plane" `p` carries a
membership predicate `mem p : (Fin d → F) → Prop` (the points it contains) and a table
polynomial `T p`. A *clique* `Y` is a set of planes that are pairwise consistent (their
polynomials agree at every shared point, in the sense of `planeConsistent` from
`PCP.RazSafra.Claim3`).

The goal is a single global degree-`≤r` polynomial `g` whose evaluation
matches `T p` at every point of every plane `p ∈ Y`. This section defines

* `coversPoint Y mem x`: some plane of `Y` contains `x`;
* `MatchesTableOn Y mem T g`: `g` reproduces every plane table on its points;

and proves

* the uniqueness of such a `g` once the clique covers more than an `r/|F|`
  fraction of `F^d` (`global_polynomial_unique`, from `mv_eq_of_agree_prob_gt`);
* the existence statement `largeClique_global_polynomial_of_interpolant`,
  which takes the interpolation step (a degree-`≤r` polynomial realising the cover values) as
  a hypothesis. Existence without it is false in this abstract model (see the counterexample
  in that theorem's docstring): it needs the plane-incidence geometry of `F^d`.
-/

open Probability
open Classical in
/--
**Covered point.**  A point `x : F^d` is covered by the clique `Y` (with
membership relation `mem`) if some plane of `Y` contains it.
-/
def coversPoint {Plane : Type*} (Y : Finset Plane)
    (mem : Plane → (Fin d → F) → Prop) (x : Fin d → F) : Prop :=
  ∃ p ∈ Y, mem p x

/--
**Cover fraction of a clique.**  The fraction of `F^d` covered by some plane of
`Y`.  Once this exceeds the Schwartz–Zippel threshold `r/|F|`, a matching global
polynomial is unique.
-/
noncomputable def coverFraction {Plane : Type*} (Y : Finset Plane)
    (mem : Plane → (Fin d → F) → Prop) : ℝ :=
  eventProb (fun x : Fin d → F => coversPoint Y mem x)

/--
**`g` matches the clique tables.**  The global polynomial `g` reproduces every
plane's table value at every point of that plane.
-/
def MatchesTableOn {Plane : Type*} (Y : Finset Plane)
    (mem : Plane → (Fin d → F) → Prop) (T : Plane → MvPolynomial (Fin d) F)
    (g : MvPolynomial (Fin d) F) : Prop :=
  ∀ p ∈ Y, ∀ x : Fin d → F, mem p x → MvPolynomial.eval x g = MvPolynomial.eval x (T p)

omit [Fintype F] [DecidableEq F] in
/--
**Two matching globals agree on the whole cover.**  If `g₁` and `g₂` both match
the clique tables, they take equal values at every covered point.
-/
theorem matches_agree_on_cover {Plane : Type*} (Y : Finset Plane)
    (mem : Plane → (Fin d → F) → Prop) (T : Plane → MvPolynomial (Fin d) F)
    {g₁ g₂ : MvPolynomial (Fin d) F}
    (h₁ : MatchesTableOn Y mem T g₁) (h₂ : MatchesTableOn Y mem T g₂)
    {x : Fin d → F} (hx : coversPoint Y mem x) :
    MvPolynomial.eval x g₁ = MvPolynomial.eval x g₂ := by
  obtain ⟨p, hpY, hpx⟩ := hx
  rw [h₁ p hpY x hpx, h₂ p hpY x hpx]

omit [DecidableEq F] in
/--
**The cover fraction lower-bounds the agreement probability of two matching
globals.**  Every covered point is an agreement point of `g₁` and `g₂`, so the
agreement probability is at least the cover fraction.
-/
theorem coverFraction_le_mvAgreementProb {Plane : Type*} (Y : Finset Plane)
    (mem : Plane → (Fin d → F) → Prop) (T : Plane → MvPolynomial (Fin d) F)
    {g₁ g₂ : MvPolynomial (Fin d) F}
    (h₁ : MatchesTableOn Y mem T g₁) (h₂ : MatchesTableOn Y mem T g₂) :
    coverFraction Y mem ≤ mvAgreementProb g₁ g₂ := by
  unfold coverFraction mvAgreementProb
  refine Probability.eventProb_mono ?_
  intro x hx
  exact matches_agree_on_cover Y mem T h₁ h₂ hx

/--
**Uniqueness of the global polynomial (RS97 Lemma 4, uniqueness half, plane
model).**  If the clique `Y` covers *more than* an `r/|F|` fraction of `F^d`,
then any two degree-`≤r` global polynomials matching the clique tables are equal.

This is the geometric form of `mv_eq_of_agree_prob_gt`: a large enough clique
pins down its global interpolant uniquely.
-/
theorem global_polynomial_unique {Plane : Type*} (Y : Finset Plane)
    (mem : Plane → (Fin d → F) → Prop) (T : Plane → MvPolynomial (Fin d) F)
    (r : ℕ) {g₁ g₂ : MvPolynomial (Fin d) F}
    (hg₁ : g₁.totalDegree ≤ r) (hg₂ : g₂.totalDegree ≤ r)
    (hcover : (r : ℝ) / (Fintype.card F : ℝ) < coverFraction Y mem)
    (h₁ : MatchesTableOn Y mem T g₁) (h₂ : MatchesTableOn Y mem T g₂) :
    g₁ = g₂ := by
  refine mv_eq_of_agree_prob_gt g₁ g₂ r hg₁ hg₂ ?_
  exact lt_of_lt_of_le hcover (coverFraction_le_mvAgreementProb Y mem T h₁ h₂)

omit [Fintype F] [DecidableEq F] in
/--
**Well-definedness of the cover-value function.**  On a *pairwise consistent*
clique, the value `eval x (T p)` is independent of which covering plane
`p ∈ Y` is used: any two planes of `Y` containing the same point `x` assign it
the same value. This is what makes the interpolation target well-defined.
-/
theorem cover_value_well_defined {Plane : Type*} (Y : Finset Plane)
    (mem : Plane → (Fin d → F) → Prop) (T : Plane → MvPolynomial (Fin d) F)
    (hpw : ∀ p ∈ Y, ∀ q ∈ Y, planeConsistent mem T p q)
    {x : Fin d → F} {p q : Plane} (hp : p ∈ Y) (hq : q ∈ Y)
    (hpx : mem p x) (hqx : mem q x) :
    MvPolynomial.eval x (T p) = MvPolynomial.eval x (T q) :=
  hpw p hp q hq x hpx hqx

omit [Fintype F] [DecidableEq F] in
/--
**Existence given a degree-`≤r` realiser of the cover values (RS97 Lemma 4,
conditional existence).**

If `g` has total degree `≤ r` and `eval x g = eval x (T p)` for every covered point `x` and
every `p ∈ Y` containing `x` (hypothesis `hreal`), then `g` matches every plane table on its
points, so `g` is a global polynomial for the clique.
-/
theorem global_polynomial_of_realiser {Plane : Type*} (Y : Finset Plane)
    (mem : Plane → (Fin d → F) → Prop) (T : Plane → MvPolynomial (Fin d) F)
    (r : ℕ) {g : MvPolynomial (Fin d) F}
    (hg : g.totalDegree ≤ r)
    (hreal : ∀ x : Fin d → F, coversPoint Y mem x →
      ∀ p ∈ Y, mem p x → MvPolynomial.eval x g = MvPolynomial.eval x (T p)) :
    g.totalDegree ≤ r ∧ MatchesTableOn Y mem T g := by
  refine ⟨hg, ?_⟩
  intro p hp x hpx
  exact hreal x ⟨p, hp, hpx⟩ p hp hpx

/--
**RS97 Lemma 4 in the abstract plane model, given the interpolation step.** If the clique `Y`
covers more than an `r/|F|` fraction of `F^d` and some degree-`≤r` polynomial realises the
cover values (`hinterp`), then there is a degree-`≤r` polynomial matching every plane table
of `Y`, and it is the unique such polynomial (`global_polynomial_unique`).

The interpolation hypothesis cannot be dropped in this abstract `mem`/`T` model, even for a
pairwise-consistent clique. Counterexample (`d = 1`, `|F| > 2r+1`): take two planes with
*disjoint* point sets `A, B` (`|A| = |B| = r+1`) carrying the constant tables `0` and `1`. They
are vacuously pairwise consistent (no shared point) and their cover `A ∪ B` exceeds the `r/|F|`
threshold, yet no degree-`≤r` univariate polynomial is `0` on `A` (which forces `g = 0`, as
`|A| > r`) and `1` on `B`. The RS97 interpolation uses the plane-incidence geometry of `F^d`
(planes meeting pairwise in lines, a dimension argument), which the abstract interface does
not capture. The hypothesis plays the role of the `_interp` hypothesis of
`rs97_theorem10_assembly_skeleton`.
-/
theorem largeClique_global_polynomial_of_interpolant {Plane : Type*} (Y : Finset Plane)
    (mem : Plane → (Fin d → F) → Prop) (T : Plane → MvPolynomial (Fin d) F)
    (r : ℕ)
    (hcover : (r : ℝ) / (Fintype.card F : ℝ) < coverFraction Y mem)
    (hinterp : ∃ g : MvPolynomial (Fin d) F, g.totalDegree ≤ r ∧
      ∀ x : Fin d → F, coversPoint Y mem x →
        ∀ p ∈ Y, mem p x → MvPolynomial.eval x g = MvPolynomial.eval x (T p)) :
    ∃ g : MvPolynomial (Fin d) F, g.totalDegree ≤ r ∧ MatchesTableOn Y mem T g ∧
      (∀ g' : MvPolynomial (Fin d) F, g'.totalDegree ≤ r →
        MatchesTableOn Y mem T g' → g' = g) := by
  obtain ⟨g, hg, hreal⟩ := hinterp
  obtain ⟨hgdeg, hmatch⟩ := global_polynomial_of_realiser Y mem T r hg hreal
  refine ⟨g, hgdeg, hmatch, ?_⟩
  intro g' hg'deg hg'match
  exact global_polynomial_unique Y mem T r hg'deg hgdeg hcover hg'match hmatch

end

end
end PCP.RazSafra
