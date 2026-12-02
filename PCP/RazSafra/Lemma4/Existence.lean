import PCP.RazSafra.Lemma4.Faithful
import PCP.RazSafra.Lemma4.PlaneIncidence
import PCP.RazSafra.Lemma4.LowDegreeReconstruction
import PCP.RazSafra.Lemma4.PlaneDensity

/-!
# Raz–Safra 1997 — Lemma 4, **existence** (the assembly)

This module combines the three concrete-geometry pieces for RS97
**Lemma 4** into the *existence* half (and then the full `∃!` paper statement) of
the interpolation lemma over concrete planes in `F³`:

* `PCP.RazSafra.Lemma4.PlaneIncidence` — well-definedness of the per-point cover value on a
  pairwise-consistent clique (`coverValueWellDefined`, and the `d = 3` instance
  `coverValueWellDefined_of_distinct_planes`).
* `PCP.RazSafra.Lemma4.LowDegreeReconstruction` — turning a value function into a global
  encoding (`reconstruct_global_planeCover` from a *realiser*; `reconstructFromLines_spec`
  building a realiser from axis-line restrictions).
* `PCP.RazSafra.Lemma4.PlaneDensity` — the coverage hypothesis `r/|F| < planeCoverFraction Y`
  from a plane-density / point-count bound (`planeDensity_imp_cover` and friends).

The axis-line reconstruction gives degree `≤ d * r`. The paper's Lemma 4 asks for total degree
`≤ r`, which needs the stronger geometric argument that the clique cover values have a
total-degree-`≤ r` realiser; that is the subject of `PCP.RazSafra.Lemma4.TightReconstruction`.

### The cover-value function

Given a clique `Y` and a table assignment `T`, the **cover value** at a point `x`
is the bivariate value read off *some* plane of `Y` covering `x` (chosen
classically), or `0` if `x` is uncovered.  Pairwise consistency
(`planesAgreeOnInter`) makes this independent of the plane chosen, so a realiser
of the cover value automatically restricts to `T p` on every plane `p ∈ Y`.
-/

namespace PCP.RazSafra
section

open scoped BigOperators
open Probability (eventProb)

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {d : ℕ}

/-! ### The cover-value function and its realisers -/

/-- The clique cover predicate: `x` lies on some plane of `Y`. -/
def cliqueCover (Y : Finset (AffPlane F d)) : (Fin d → F) → Prop :=
  fun x => ∃ p ∈ Y, AffPlane.mem p x

/--
**Cover value** of a clique at a point.  If `x` is covered by some plane `p ∈ Y`
(via parameters `st`), the value is `MvPolynomial.eval st (T p)` for a classically
chosen such `(p, st)`; otherwise `0`.  On a pairwise-consistent clique this is
independent of the choice (`coverValue_eq_of_covered`).
-/
def coverValue (Y : Finset (AffPlane F d)) (T : AffPlane F d → MvPolynomial (Fin 2) F)
    (x : Fin d → F) : F := by
  classical
  exact
    if h : cliqueCover Y x then
      MvPolynomial.eval (Classical.choose (Classical.choose_spec h).2) (T (Classical.choose h))
    else 0

omit [Fintype F] [DecidableEq F] in
/--
**The cover value at a covered point equals the table value, on a consistent
clique.**  If `p ∈ Y` covers `x` via parameters `st`, and the clique is pairwise
consistent on intersections, then `coverValue Y T x = MvPolynomial.eval st (T p)`.

Even though `coverValue` is defined via a
classical choice of covering plane, consistency
(`coverValueWellDefined`/`planesAgreeOnInter`) forces the value to agree with the
one read off *any* covering plane.
-/
theorem coverValue_eq_of_covered
    (Y : Finset (AffPlane F d)) (T : AffPlane F d → MvPolynomial (Fin 2) F)
    (hpw : ∀ p ∈ Y, ∀ q ∈ Y, planesAgreeOnInter (T p) (T q) p q)
    {x : Fin d → F} {p : AffPlane F d} (hp : p ∈ Y) {st : Fin 2 → F}
    (hst : p.pointAt st = x) :
    coverValue Y T x = MvPolynomial.eval st (T p) := by
  classical
  have hcov : cliqueCover Y x := ⟨p, hp, st, hst⟩
  -- Unfold the classical choice in `coverValue`.
  unfold coverValue
  rw [dite_eq_left hcov]
  -- The chosen plane `q := Classical.choose hcov` lies in `Y` and covers `x`.
  set q := Classical.choose hcov with hqdef
  have hqspec := Classical.choose_spec hcov
  -- `hqspec : q ∈ Y ∧ AffPlane.mem q x`
  set su := Classical.choose hqspec.2 with hsudef
  have hsuspec : q.pointAt su = x := Classical.choose_spec hqspec.2
  -- Well-definedness: the value from `q` equals the value from `p`.
  -- `coverValueWellDefined` gives `eval su (T q) = eval st (T p)`.
  exact coverValueWellDefined Y T hpw hqspec.1 hp hsuspec hst

omit [Fintype F] [DecidableEq F] in
/--
**A realiser of the cover value restricts to `T` on every plane.**

If `g` realises `coverValue Y T` on the clique cover (`RealisesOnCover`) and the
clique is pairwise consistent on intersections, then `g` restricts to the table
`T p` on every plane `p ∈ Y` in the pointwise sense of `restrictsToPlane`.

Proof: for `p ∈ Y` and any parameter `st`, the point `x := p.pointAt st` is
covered by `p`, so the realiser gives `eval x g = coverValue Y T x`, and
`coverValue_eq_of_covered` rewrites the right side to `eval st (T p)`.
-/
theorem realiser_restrictsToPlane
    (Y : Finset (AffPlane F d)) (T : AffPlane F d → MvPolynomial (Fin 2) F)
    (hpw : ∀ p ∈ Y, ∀ q ∈ Y, planesAgreeOnInter (T p) (T q) p q)
    {g : MvPolynomial (Fin d) F}
    (hreal : RealisesOnCover (coverValue Y T) (cliqueCover Y) g)
    {p : AffPlane F d} (hp : p ∈ Y) :
    restrictsToPlane g p (T p) := by
  intro st
  have hcov : cliqueCover Y (p.pointAt st) := ⟨p, hp, st, rfl⟩
  have h1 : MvPolynomial.eval (p.pointAt st) g = coverValue Y T (p.pointAt st) :=
    hreal (p.pointAt st) hcov
  rw [h1, coverValue_eq_of_covered Y T hpw hp (rfl)]

omit [Fintype F] [DecidableEq F] in
/--
**Plane restrictions realise the clique cover value.**

The converse of `realiser_restrictsToPlane`: if a polynomial
restricts to the table on every plane of a pairwise-consistent clique, then it
realises the well-defined cover value at every covered point.  This is the form
needed after constructing an explicit interpolant and before applying the tight
degree-descent argument.
-/
theorem realisesOnCover_of_restrictsToPlane
    (Y : Finset (AffPlane F d)) (T : AffPlane F d → MvPolynomial (Fin 2) F)
    (hpw : ∀ p ∈ Y, ∀ q ∈ Y, planesAgreeOnInter (T p) (T q) p q)
    {g : MvPolynomial (Fin d) F}
    (hrest : ∀ p ∈ Y, restrictsToPlane g p (T p)) :
    RealisesOnCover (coverValue Y T) (cliqueCover Y) g := by
  intro x hx
  rcases hx with ⟨p, hp, st, hst⟩
  calc
    MvPolynomial.eval x g = MvPolynomial.eval (p.pointAt st) g := by
      rw [hst]
    _ = MvPolynomial.eval st (T p) := hrest p hp st
    _ = coverValue Y T x := (coverValue_eq_of_covered Y T hpw hp hst).symm

/-! ### Existence from a realiser (unconditional given the realiser) -/

omit [Fintype F] [DecidableEq F] in
/--
**RS97 Lemma 4 — existence, from a realiser.**

Given a clique `Y` of planes, a table `T` that is pairwise consistent on
intersections, and a degree-`≤r` polynomial `g` realising the cover value on the
clique cover, `g` is a degree-`≤r` encoding restricting to `T` on all of `Y`.

No coverage threshold is needed; the realiser carries the interpolation content.
-/
theorem rs97_lemma4_existence_of_realiser
    (Y : Finset (AffPlane F d)) (T : AffPlane F d → MvPolynomial (Fin 2) F) (r : ℕ)
    (hpw : ∀ p ∈ Y, ∀ q ∈ Y, planesAgreeOnInter (T p) (T q) p q)
    (hreal : ∃ g : MvPolynomial (Fin d) F, g.totalDegree ≤ r ∧
      RealisesOnCover (coverValue Y T) (cliqueCover Y) g) :
    ∃ g : MvPolynomial (Fin d) F, g.totalDegree ≤ r ∧
      ∀ p ∈ Y, restrictsToPlane g p (T p) := by
  classical
  obtain ⟨g, hg, hrg⟩ := hreal
  refine ⟨g, hg, ?_⟩
  intro p hp
  exact realiser_restrictsToPlane Y T hpw hrg hp

/--
**Existence of a realiser from the line-restriction reconstruction.**

If the cover value of the clique is degree-`≤r` on every axis-parallel line, the
multivariate reconstruction (`reconstructFromLines_spec`) produces a
degree-`≤ d * r` polynomial reproducing it everywhere — in particular a realiser
on the clique cover.

The degree bound is `d * r` because the tensor-Lagrange reconstruction controls the degree in
each variable (`≤ r`), not the total degree.
-/
theorem realiser_of_lowDegreeOnLines
    (Y : Finset (AffPlane F d)) (T : AffPlane F d → MvPolynomial (Fin 2) F) (r : ℕ)
    (hLDL : LowDegreeOnLines (coverValue Y T) r) :
    ∃ g : MvPolynomial (Fin d) F, g.totalDegree ≤ d * r ∧
      RealisesOnCover (coverValue Y T) (cliqueCover Y) g := by
  obtain ⟨g, hg, hagree⟩ := reconstructFromLines_spec (coverValue Y T) r hLDL
  refine ⟨g, hg, ?_⟩
  intro x _hx
  exact hagree x

/--
**RS97 Lemma 4 — existence over concrete planes, via line restrictions.**

Assembles the existence half from the geometric input that the clique's cover
value is degree-`≤r` on every axis-parallel line.  The reconstruction produces a
degree-`≤ d * r` global encoding restricting to `T` on all of `Y`; the degree bound `d * r`
comes from the axis-line reconstruction.
-/
theorem rs97_lemma4_existence_of_lowDegreeOnLines
    (Y : Finset (AffPlane F d)) (T : AffPlane F d → MvPolynomial (Fin 2) F) (r : ℕ)
    (hpw : ∀ p ∈ Y, ∀ q ∈ Y, planesAgreeOnInter (T p) (T q) p q)
    (hLDL : LowDegreeOnLines (coverValue Y T) r) :
    ∃ g : MvPolynomial (Fin d) F, g.totalDegree ≤ d * r ∧
      ∀ p ∈ Y, restrictsToPlane g p (T p) :=
  rs97_lemma4_existence_of_realiser Y T (d * r) hpw
    (realiser_of_lowDegreeOnLines Y T r hLDL)

/-! ### The full paper statement: existence + uniqueness (`∃!`) -/

/--
**RS97 Lemma 4 (Interpolation), concrete `F^d`, existence + uniqueness — from a
realiser.**

Given a pairwise-consistent clique `Y` covering more than an `r/|F|` fraction of
`F^d`, together with a degree-`≤r` realiser of the cover value, there is
**exactly one** degree-`≤r` encoding restricting to `T` on every plane of `Y`.

Existence: `rs97_lemma4_existence_of_realiser`.  Uniqueness: `rs97_lemma4_unique`
(via `rs97_lemma4_of_interpolant`).  This is the full paper "there exists exactly one"
conclusion, with the realiser carrying the interpolation content.
-/
theorem rs97_lemma4_existsUnique_of_realiser
    (Y : Finset (AffPlane F d)) (T : AffPlane F d → MvPolynomial (Fin 2) F) (r : ℕ)
    (hcover : (r : ℝ) / (Fintype.card F : ℝ) < planeCoverFraction Y)
    (hpw : ∀ p ∈ Y, ∀ q ∈ Y, planesAgreeOnInter (T p) (T q) p q)
    (hreal : ∃ g : MvPolynomial (Fin d) F, g.totalDegree ≤ r ∧
      RealisesOnCover (coverValue Y T) (cliqueCover Y) g) :
    ∃ g : MvPolynomial (Fin d) F, g.totalDegree ≤ r ∧
      (∀ p ∈ Y, restrictsToPlane g p (T p)) ∧
      (∀ g' : MvPolynomial (Fin d) F, g'.totalDegree ≤ r →
        (∀ p ∈ Y, restrictsToPlane g' p (T p)) → g' = g) :=
  rs97_lemma4_of_interpolant Y T r hcover
    (rs97_lemma4_existence_of_realiser Y T r hpw hreal)

/-! ### Headline statements over concrete planes in `F³`

The paper's `d = 3` case.  Existence is driven by the geometric input that the
clique's cover value is degree-`≤r` on every axis-parallel line
(`LowDegreeOnLines`), which the line-reconstruction piece turns into a global
encoding of total degree `≤ 3 * r`; uniqueness is fed by the coverage threshold,
which the density piece supplies from a covered-point count.
-/

/--
**RS97 Lemma 4 — existence over concrete planes in `F³`.**

Given a clique `Y` of affine planes in `F³`, a table assignment `T` that is
pairwise consistent on intersections, and the geometric input that the clique's
cover value is degree-`≤r` on every axis-parallel line, there exists a global
encoding `g` of total degree `≤ 3 * r` restricting to `T` on every plane of `Y`.

The degree bound `3 * r` (= `d * r` with `d = 3`) comes from the line reconstruction, which
controls per-variable rather than total degree.  The total-degree `≤ r` interpolation of the
paper is treated in `TightReconstruction`.
-/
theorem rs97_lemma4_existence
    (Y : Finset (AffPlane F 3)) (T : AffPlane F 3 → MvPolynomial (Fin 2) F) (r : ℕ)
    (hpw : ∀ p ∈ Y, ∀ q ∈ Y, planesAgreeOnInter (T p) (T q) p q)
    (hLDL : LowDegreeOnLines (coverValue Y T) r) :
    ∃ g : MvPolynomial (Fin 3) F, g.totalDegree ≤ 3 * r ∧
      ∀ p ∈ Y, restrictsToPlane g p (T p) :=
  rs97_lemma4_existence_of_lowDegreeOnLines Y T r hpw hLDL

/--
**RS97 Lemma 4 (Interpolation) over concrete planes in `F³` — the full paper
statement (`∃!`).**

Given a pairwise-consistent clique `Y` of planes in `F³` covering more than a
`(3 * r)/|F|` fraction of `F³`, and the geometric input that the cover value is
degree-`≤r` on every axis-parallel line, there exists **exactly one** total-degree
`≤ 3 * r` encoding `g` restricting to `T` on every plane of `Y`.

Existence: `rs97_lemma4_existence` (degree `3 * r`).  Uniqueness:
`rs97_lemma4_unique`.  This is the paper's "there exists exactly one" conclusion in
dimension `3`, with the `3 * r` degree bound produced by axis-line reconstruction.
-/
theorem rs97_lemma4_existsUnique
    (Y : Finset (AffPlane F 3)) (T : AffPlane F 3 → MvPolynomial (Fin 2) F) (r : ℕ)
    (hcover : (3 * r : ℝ) / (Fintype.card F : ℝ) < planeCoverFraction Y)
    (hpw : ∀ p ∈ Y, ∀ q ∈ Y, planesAgreeOnInter (T p) (T q) p q)
    (hLDL : LowDegreeOnLines (coverValue Y T) r) :
    ∃ g : MvPolynomial (Fin 3) F, g.totalDegree ≤ 3 * r ∧
      (∀ p ∈ Y, restrictsToPlane g p (T p)) ∧
      (∀ g' : MvPolynomial (Fin 3) F, g'.totalDegree ≤ 3 * r →
        (∀ p ∈ Y, restrictsToPlane g' p (T p)) → g' = g) := by
  have hcover' : ((3 * r : ℕ) : ℝ) / (Fintype.card F : ℝ) < planeCoverFraction Y := by
    push_cast
    exact_mod_cast hcover
  exact rs97_lemma4_of_interpolant Y T (3 * r) hcover'
    (rs97_lemma4_existence Y T r hpw hLDL)

/--
**RS97 Lemma 4 over `F³` — `∃!` with coverage supplied by the plane-density
piece.**

Instead of assuming the coverage fraction directly, the
coverage hypothesis is produced by `planeDensity_imp_cover` from a covered-point
count `m` (the incidence-geometric content of the paper's `|Y| > α⁺|S₂|` density
bound).  Everything else is as in `rs97_lemma4_existsUnique`.
-/
theorem rs97_lemma4_existsUnique_of_density
    [DecidableEq (Fin 3 → F)]
    (Y : Finset (AffPlane F 3)) (T : AffPlane F 3 → MvPolynomial (Fin 2) F) (r m : ℕ)
    (hpoints : m ≤ (Y.biUnion AffPlane.points).card)
    (hcount : (3 * r : ℝ) / (Fintype.card F : ℝ) <
      (m : ℝ) / (Fintype.card (Fin 3 → F) : ℝ))
    (hpw : ∀ p ∈ Y, ∀ q ∈ Y, planesAgreeOnInter (T p) (T q) p q)
    (hLDL : LowDegreeOnLines (coverValue Y T) r) :
    ∃ g : MvPolynomial (Fin 3) F, g.totalDegree ≤ 3 * r ∧
      (∀ p ∈ Y, restrictsToPlane g p (T p)) ∧
      (∀ g' : MvPolynomial (Fin 3) F, g'.totalDegree ≤ 3 * r →
        (∀ p ∈ Y, restrictsToPlane g' p (T p)) → g' = g) := by
  have hcount' : ((3 * r : ℕ) : ℝ) / (Fintype.card F : ℝ) <
      (m : ℝ) / (Fintype.card (Fin 3 → F) : ℝ) := by
    push_cast; exact_mod_cast hcount
  have hcover : ((3 * r : ℕ) : ℝ) / (Fintype.card F : ℝ) < planeCoverFraction Y :=
    planeDensity_imp_cover Y (3 * r) m hpoints hcount'
  exact rs97_lemma4_of_interpolant Y T (3 * r) hcover
    (rs97_lemma4_existence Y T r hpw hLDL)

end

end
end PCP.RazSafra
