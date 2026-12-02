import PCP.RazSafra.Lemma4.PlaneReconstruction
import PCP.RazSafra.Lemma4.LeadingForms
import PCP.RazSafra.Lemma4.LowDegreeReconstruction
import PCP.RazSafra.Lemma4.Existence
import PCP.RazSafra.Lemma4.PlaneIncidence
import PCP.Polynomial.RootUniqueness
import Probability.Events.FiniteField

/-!
# Raz–Safra 1997 — Lemma 4, existence with total degree `≤ r`

This module proves the total-degree-`≤ r` reconstruction of RS97 (Raz–Safra)
**Lemma 4** over planes in `F³`, improving the per-variable bound `d·r = 3·r`
of `rs97_lemma4_existence`.

The mathematical idea is the **leading-form degree descent** of
`PCP.RazSafra.Lemma4.PlaneReconstruction` (the coefficient identity
`restrictToLine_coeff_totalDegree`), stated for directions in
`PCP.RazSafra.Lemma4.LeadingForms`:

> If `g` has total degree `D`, and along some line `ℓ` whose direction `ℓ.dir`
> does *not* annihilate the leading form `homogeneousComponent D g`, the
> univariate restriction `restrictToLine g ℓ` has degree `≤ r`, then `D ≤ r`.

The file proves, in order:

* `totalDegree_le_of_tightDescentWitness`: the descent, for a *good-direction line* `ℓ`
  (leading form non-vanishing at `ℓ.dir`) along which `restrictToLine g ℓ` has
  degree `≤ r` (a `TightDescentWitness`);
* `tightDescentWitness_of_cliqueDirections`: such a line exists among the in-plane lines of
  the clique when the clique's direction pool exceeds the Schwartz–Zippel fraction;
* `rs97_lemma4_existence_tight_of_realiser` and its variants: a realiser of the cover value
  with such a line has total degree `≤ r` and restricts to `T` on every plane of `Y`;
* `rs97_lemma4_existence_tight` and `rs97_lemma4_existsUnique_tight`: existence, and with
  the uniqueness half (`rs97_lemma4_unique` / `rs97_lemma4_of_interpolant`) the paper's `∃!`.

On a finite field, the line restrictions of a realiser have degree `≤ r` once its total
degree is below `|F|` (`realiser_inPlaneLine_lowDegree_of_directionProb`). So
`rs97_lemma4_existence_tight` assumes, besides the axis-line hypothesis `hLDL`, only the
direction-density bound `hdir` for the reconstructed realiser; this file does not derive `hdir`
from the paper's large-clique hypothesis.
-/

namespace PCP.RazSafra
section

open scoped BigOperators
open Probability (eventProb)
open MvPolynomial (homogeneousComponent)

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {d : ℕ}

/-! ### The descent witness and the total-degree bound `r` -/

/--
**A good-direction degree-`≤r` line witness for `g`.**

`ℓ` is a line whose direction `ℓ.dir` does not annihilate the leading form of `g`,
and along which `g`'s univariate restriction has degree `≤ r`. By the leading-form descent
(`totalDegree_le_of_restrictToLine_natDegree_le`), the existence of such a line
forces `g.totalDegree ≤ r`.

In the RS97 reconstruction a clique plane supplies an in-plane line in a direction where the
global encoding's leading form survives, and along that line the encoding restricts to the
plane's degree-`≤r` bivariate table.
-/
def TightDescentWitness (g : MvPolynomial (Fin d) F) (r : ℕ) : Prop :=
  ∃ ℓ : AffLine F d,
    MvPolynomial.eval ℓ.dir (homogeneousComponent g.totalDegree g) ≠ 0 ∧
    (restrictToLine g ℓ).natDegree ≤ r

omit [Fintype F] [DecidableEq F] in
/--
**The descent: a `TightDescentWitness` forces total degree `≤ r`.**

The leading-form descent `totalDegree_le_of_restrictToLine_natDegree_le` applied to the line
of a `TightDescentWitness`.
-/
theorem totalDegree_le_of_tightDescentWitness
    {g : MvPolynomial (Fin d) F} {r : ℕ} (w : TightDescentWitness g r) :
    g.totalDegree ≤ r := by
  obtain ⟨ℓ, hgood, hdeg⟩ := w
  exact totalDegree_le_of_restrictToLine_natDegree_le g ℓ r hgood hdeg

/-! ### Deriving the descent witness from a clique's good directions

A clique supplies a pool of in-plane line directions (`cliqueDirections`). If the pool is
large enough, the leading form of `g` survives at one of them (`exists_good_direction`), and
along the corresponding in-plane line the realiser's restriction has degree `≤ r`. -/

/-- The in-plane line of plane `p` through its base in direction `p.lineDir s t`. -/
def AffPlane.inPlaneLine (p : AffPlane F d) (s t : F) : AffLine F d where
  base := p.base
  dir := p.lineDir s t

/-- The corresponding coordinate line in the plane chart, through `(0,0)`. -/
def AffPlane.inPlaneParamLine (s t : F) : AffLine F 2 where
  base := fun _ => 0
  dir := ![s, t]

omit [Fintype F] [DecidableEq F] in
@[simp] theorem AffPlane.inPlaneLine_dir (p : AffPlane F d) (s t : F) :
    (p.inPlaneLine s t).dir = p.lineDir s t := rfl

omit [Fintype F] [DecidableEq F] in
@[simp] theorem AffPlane.inPlaneLine_base (p : AffPlane F d) (s t : F) :
    (p.inPlaneLine s t).base = p.base := rfl

omit [Fintype F] [DecidableEq F] in
@[simp] theorem AffPlane.inPlaneParamLine_base (s t : F) :
    (AffPlane.inPlaneParamLine (F := F) s t).base = 0 := rfl

omit [Fintype F] [DecidableEq F] in
@[simp] theorem AffPlane.inPlaneParamLine_dir (s t : F) :
    (AffPlane.inPlaneParamLine (F := F) s t).dir = ![s, t] := rfl

omit [Fintype F] [DecidableEq F] in
/--
The ambient in-plane line and the coordinate line are aligned: parameter `u`
on the ambient line is the plane point at coordinate `(u*s, u*t)`.
-/
theorem AffPlane.inPlaneLine_pointAt
    (p : AffPlane F d) (s t u : F) :
    (p.inPlaneLine s t).pointAt u =
      p.pointAt ((AffPlane.inPlaneParamLine (F := F) s t).pointAt u) := by
  ext i
  simp only [AffPlane.inPlaneLine, AffPlane.inPlaneParamLine, AffLine.pointAt,
    AffPlane.pointAt, AffPlane.lineDir, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

omit [Fintype F] [DecidableEq F] in
/--
On an in-plane line of a clique plane, the cover value is exactly the
corresponding restriction of that plane table.
-/
theorem coverValue_eq_on_inPlaneLine
    (Y : Finset (AffPlane F d)) (T : AffPlane F d → MvPolynomial (Fin 2) F)
    (hpw : ∀ p ∈ Y, ∀ q ∈ Y, planesAgreeOnInter (T p) (T q) p q)
    {p : AffPlane F d} (hp : p ∈ Y) (s t u : F) :
    coverValue Y T ((p.inPlaneLine s t).pointAt u) =
      MvPolynomial.eval ((AffPlane.inPlaneParamLine (F := F) s t).pointAt u) (T p) :=
  coverValue_eq_of_covered Y T hpw hp
    (AffPlane.inPlaneLine_pointAt p s t u).symm

omit [Fintype F] [DecidableEq F] in
/--
If the table entry of a clique plane `p` has degree `≤ r`, the cover value restricted to any
in-plane line of `p` is given by a univariate polynomial of degree `≤ r`. This is a pointwise
statement about values; `realiser_inPlaneLine_lowDegree_of_directionProb` turns it into a
bound on the line restrictions of a realiser polynomial.
-/
theorem coverValue_inPlaneLine_lowDegree
    (Y : Finset (AffPlane F d)) (T : AffPlane F d → MvPolynomial (Fin 2) F)
    (r : ℕ)
    (hpw : ∀ p ∈ Y, ∀ q ∈ Y, planesAgreeOnInter (T p) (T q) p q)
    {p : AffPlane F d} (hp : p ∈ Y) (hpdeg : (T p).totalDegree ≤ r)
    (s t : F) :
    ∃ q : Polynomial F, q.natDegree ≤ r ∧
      ∀ u : F, coverValue Y T ((p.inPlaneLine s t).pointAt u) = q.eval u := by
  let coordLine := AffPlane.inPlaneParamLine (F := F) s t
  refine ⟨restrictToLine (T p) coordLine,
    (restrictToLine_natDegree_le (T p) coordLine).trans hpdeg, ?_⟩
  intro u
  exact (coverValue_eq_on_inPlaneLine Y T hpw hp s t u).trans
    (restrictToLine_eval (T p) coordLine u).symm

lemma restrictToLine_natDegree_le_of_eq_on_inPlaneLine_of_totalDegree_lt_card
    (Y : Finset (AffPlane F d)) (T : AffPlane F d → MvPolynomial (Fin 2) F)
    (r : ℕ)
    (hpw : ∀ p ∈ Y, ∀ q ∈ Y, planesAgreeOnInter (T p) (T q) p q)
    (hTdeg : ∀ p ∈ Y, (T p).totalDegree ≤ r)
    {g : MvPolynomial (Fin d) F}
    (hreal : RealisesOnCover (coverValue Y T) (cliqueCover Y) g)
    (hglt : g.totalDegree < Fintype.card F)
    {p : AffPlane F d} (hp : p ∈ Y) (s t : F) :
    (restrictToLine g (p.inPlaneLine s t)).natDegree ≤ r := by
  classical
  let ambientLine := p.inPlaneLine s t
  let coordLine := AffPlane.inPlaneParamLine (F := F) s t
  by_cases hrlt : r < Fintype.card F
  · have hmaxlt : max g.totalDegree r < Fintype.card F := max_lt hglt hrlt
    have hgdeg :
        (restrictToLine g ambientLine).natDegree ≤ max g.totalDegree r :=
      (restrictToLine_natDegree_le g ambientLine).trans (le_max_left _ _)
    have hqdeg :
        (restrictToLine (T p) coordLine).natDegree ≤ max g.totalDegree r :=
      ((restrictToLine_natDegree_le (T p) coordLine).trans (hTdeg p hp)).trans
        (le_max_right _ _)
    have heq :
        restrictToLine g ambientLine = restrictToLine (T p) coordLine := by
      refine PCP.polynomial_eq_of_natDegree_le_of_eq_on_finset
        (p := restrictToLine g ambientLine) (q := restrictToLine (T p) coordLine)
        (S := (Finset.univ : Finset F)) (d := max g.totalDegree r)
        hgdeg hqdeg ?_ ?_
      · simpa using hmaxlt
      · intro u _hu
        calc
          (restrictToLine g ambientLine).eval u
              = MvPolynomial.eval (ambientLine.pointAt u) g := restrictToLine_eval g ambientLine u
          _ = coverValue Y T (ambientLine.pointAt u) := by
                refine hreal (ambientLine.pointAt u) ?_
                refine ⟨p, hp, coordLine.pointAt u, ?_⟩
                exact (AffPlane.inPlaneLine_pointAt p s t u).symm
          _ = MvPolynomial.eval (coordLine.pointAt u) (T p) :=
                coverValue_eq_on_inPlaneLine Y T hpw hp s t u
          _ = (restrictToLine (T p) coordLine).eval u :=
                (restrictToLine_eval (T p) coordLine u).symm
    rw [heq]
    exact (restrictToLine_natDegree_le (T p) coordLine).trans (hTdeg p hp)
  · have hcard_le_r : Fintype.card F ≤ r := le_of_not_gt hrlt
    exact (restrictToLine_natDegree_le g ambientLine).trans
      ((Nat.le_of_lt hglt).trans hcard_le_r)

theorem realiser_inPlaneLine_lowDegree_of_directionProb
    (Y : Finset (AffPlane F d)) (T : AffPlane F d → MvPolynomial (Fin 2) F)
    (r : ℕ)
    (hpw : ∀ p ∈ Y, ∀ q ∈ Y, planesAgreeOnInter (T p) (T q) p q)
    (hTdeg : ∀ p ∈ Y, (T p).totalDegree ≤ r)
    {g : MvPolynomial (Fin d) F}
    (hreal : RealisesOnCover (coverValue Y T) (cliqueCover Y) g)
    (hbig : (g.totalDegree : ℝ) / (Fintype.card F : ℝ)
      < eventProb (fun v : Fin d → F => v ∈ cliqueDirections Y)) :
    ∀ p ∈ Y, ∀ s t : F,
      (restrictToLine g (p.inPlaneLine s t)).natDegree ≤ r := by
  classical
  have hprob_le :
      eventProb (fun v : Fin d → F => v ∈ cliqueDirections Y) ≤ 1 :=
    Probability.eventProb_le_one _
  have hdiv_lt_one :
      (g.totalDegree : ℝ) / (Fintype.card F : ℝ) < 1 :=
    lt_of_lt_of_le hbig hprob_le
  have hcard_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by
    have := Fintype.card_pos (α := F)
    exact_mod_cast this
  have hcard_ne : (Fintype.card F : ℝ) ≠ 0 := ne_of_gt hcard_pos
  have hglt_real : (g.totalDegree : ℝ) < (Fintype.card F : ℝ) := by
    have hmul := mul_lt_mul_of_pos_right hdiv_lt_one hcard_pos
    field_simp [hcard_ne] at hmul
    exact hmul
  have hglt : g.totalDegree < Fintype.card F := by
    exact_mod_cast hglt_real
  intro p hp s t
  exact restrictToLine_natDegree_le_of_eq_on_inPlaneLine_of_totalDegree_lt_card
    Y T r hpw hTdeg hreal hglt hp s t

/--
**A clique whose in-plane line restrictions of `g` are degree-`≤r`, with a large
direction pool, yields a `TightDescentWitness`.**

Inputs:
* `hg` — `g ≠ 0` (so its leading form is nonzero, via
  `homogeneousComponent_totalDegree_ne_zero`);
* `hbig` — the clique's direction pool `cliqueDirections Y` exceeds the
  Schwartz–Zippel vanishing fraction `g.totalDegree / |F|` (so a good direction
  exists, via `exists_good_direction`);
* `hlines` — along *every* in-plane line of *every* clique plane, the realiser's
  univariate restriction has degree `≤ r`.

The proof picks a good direction `v = p.lineDir s t` (`p ∈ Y`) from the pool and takes
the in-plane line `p.inPlaneLine s t` as the witness.
-/
theorem tightDescentWitness_of_cliqueDirections
    (Y : Finset (AffPlane F d)) (g : MvPolynomial (Fin d) F) (r : ℕ)
    (hg : g ≠ 0)
    (hbig : (g.totalDegree : ℝ) / (Fintype.card F : ℝ)
      < eventProb (fun v : Fin d → F => v ∈ cliqueDirections Y))
    (hlines : ∀ p ∈ Y, ∀ s t : F,
      (restrictToLine g (p.inPlaneLine s t)).natDegree ≤ r) :
    TightDescentWitness g r := by
  classical
  -- The leading form is nonzero.
  have hlead : homogeneousComponent g.totalDegree g ≠ 0 :=
    homogeneousComponent_totalDegree_ne_zero hg
  -- Transfer the counting bound: the leading form's total degree is `≤ g.totalDegree`,
  -- so the (smaller) Schwartz–Zippel fraction is still below the pool size.
  have hFpos : (0 : ℝ) < (Fintype.card F : ℝ) := by
    have := Fintype.card_pos (α := F); exact_mod_cast this
  have hdeg_eq : (homogeneousComponent g.totalDegree g).totalDegree = g.totalDegree :=
    (MvPolynomial.homogeneousComponent_isHomogeneous g.totalDegree g).totalDegree hlead
  have hbig' : ((homogeneousComponent g.totalDegree g).totalDegree : ℝ)
      / (Fintype.card F : ℝ)
      < eventProb (fun v : Fin d → F => v ∈ cliqueDirections Y) := by
    rw [hdeg_eq]; exact hbig
  -- A good direction in the pool: the leading form survives there.
  obtain ⟨v, hvmem, hvne⟩ :=
    exists_good_direction (homogeneousComponent g.totalDegree g) hlead
      (cliqueDirections Y) hbig'
  -- Identify the good direction as an in-plane direction of some clique plane.
  obtain ⟨p, hpY, s, t, hst⟩ := (mem_cliqueDirections Y v).mp hvmem
  refine ⟨p.inPlaneLine s t, ?_, hlines p hpY s t⟩
  -- The line direction is exactly `v`, where the leading form is nonzero.
  rw [AffPlane.inPlaneLine_dir, hst]
  exact hvne

/-! ### Existence with total degree `≤ r` from a realiser with a descent witness -/

omit [Fintype F] [DecidableEq F] in
/--
**RS97 Lemma 4 — existence with total degree `≤ r`, from a realiser with a descent witness.**

Given a pairwise-consistent clique `Y`, a realiser `g` of the cover value on the
clique cover, and a `TightDescentWitness` for `g` (a good-direction line along
which `g` is degree-`≤r`), the realiser has total degree `≤ r` and restricts to
`T` on every plane of `Y`.

The descent witness bounds the realiser's total degree by `r`, and `realiser_restrictsToPlane`
gives the per-plane restriction.
-/
theorem rs97_lemma4_existence_tight_of_realiser
    (Y : Finset (AffPlane F d)) (T : AffPlane F d → MvPolynomial (Fin 2) F) (r : ℕ)
    (hpw : ∀ p ∈ Y, ∀ q ∈ Y, planesAgreeOnInter (T p) (T q) p q)
    {g : MvPolynomial (Fin d) F}
    (hreal : RealisesOnCover (coverValue Y T) (cliqueCover Y) g)
    (w : TightDescentWitness g r) :
    ∃ g : MvPolynomial (Fin d) F, g.totalDegree ≤ r ∧
      ∀ p ∈ Y, restrictsToPlane g p (T p) := by
  refine ⟨g, totalDegree_le_of_tightDescentWitness w, ?_⟩
  intro p hp
  exact realiser_restrictsToPlane Y T hpw hreal hp

/-! ### Existence with total degree `≤ r` from a large direction pool -/

/--
**RS97 Lemma 4 — existence with total degree `≤ r`, from a realiser and a direction pool.**

Given a pairwise-consistent clique `Y`, a realiser `g` of the cover value, a
counting hypothesis `hbig` (the clique's direction pool exceeds the
Schwartz–Zippel vanishing fraction), and the hypothesis `hlines` (along every in-plane line
of every clique plane, `g`'s univariate restriction has degree `≤ r`), the realiser has total
degree `≤ r` and restricts to `T` on every plane of `Y`.

The case `g = 0` is immediate; for `g ≠ 0` the bound comes from the witness of
`tightDescentWitness_of_cliqueDirections`.
-/
theorem rs97_lemma4_existence_tight_of_realiser_directions
    (Y : Finset (AffPlane F d)) (T : AffPlane F d → MvPolynomial (Fin 2) F) (r : ℕ)
    (hpw : ∀ p ∈ Y, ∀ q ∈ Y, planesAgreeOnInter (T p) (T q) p q)
    {g : MvPolynomial (Fin d) F}
    (hreal : RealisesOnCover (coverValue Y T) (cliqueCover Y) g)
    (hbig : (g.totalDegree : ℝ) / (Fintype.card F : ℝ)
      < eventProb (fun v : Fin d → F => v ∈ cliqueDirections Y))
    (hlines : ∀ p ∈ Y, ∀ s t : F,
      (restrictToLine g (p.inPlaneLine s t)).natDegree ≤ r) :
    ∃ g : MvPolynomial (Fin d) F, g.totalDegree ≤ r ∧
      ∀ p ∈ Y, restrictsToPlane g p (T p) := by
  classical
  by_cases hg : g = 0
  · -- Degenerate case: the zero polynomial has total degree `0 ≤ r`.
    refine ⟨g, ?_, ?_⟩
    · simp [hg]
    · intro p hp
      exact realiser_restrictsToPlane Y T hpw hreal hp
  · -- Nonzero case: build the descent witness and collapse the degree.
    have w : TightDescentWitness g r :=
      tightDescentWitness_of_cliqueDirections Y g r hg hbig hlines
    exact rs97_lemma4_existence_tight_of_realiser Y T r hpw hreal w

/--
Final degree reduction from a cover realiser.

If `g` realises the clique cover value, every clique table has degree `≤ r`, and
the clique's direction pool beats the Schwartz-Zippel threshold for the leading
form of `g`, then the leading-form descent forces `g.totalDegree ≤ r`.
-/
theorem totalDegree_le_of_realisesOnCover_of_directionProb
    (Y : Finset (AffPlane F d)) (T : AffPlane F d → MvPolynomial (Fin 2) F) (r : ℕ)
    (hpw : ∀ p ∈ Y, ∀ q ∈ Y, planesAgreeOnInter (T p) (T q) p q)
    (hTdeg : ∀ p ∈ Y, (T p).totalDegree ≤ r)
    {g : MvPolynomial (Fin d) F}
    (hreal : RealisesOnCover (coverValue Y T) (cliqueCover Y) g)
    (hdir : (g.totalDegree : ℝ) / (Fintype.card F : ℝ)
      < eventProb (fun v : Fin d → F => v ∈ cliqueDirections Y)) :
    g.totalDegree ≤ r := by
  classical
  by_cases hg : g = 0
  · simp [hg]
  · have hlines :=
      realiser_inPlaneLine_lowDegree_of_directionProb Y T r hpw hTdeg hreal hdir
    exact totalDegree_le_of_tightDescentWitness
      (tightDescentWitness_of_cliqueDirections Y g r hg hdir hlines)

/--
Final degree reduction for an explicit interpolant.

If `g` has total degree `≤ 2*r`, restricts to the degree-`≤r` table on every plane of the
pairwise-consistent clique, and the clique direction pool has probability greater than
`2*r/|F|`, then `g` has total degree `≤ r`. It is applied to the polynomial of total degree
`≤ 2*r` produced by the normalized rich-stack construction in `PCP.RazSafra.LowDegreeTest`.
-/
theorem totalDegree_le_of_twoR_interpolant_restrictsToPlane
    (Y : Finset (AffPlane F d)) (T : AffPlane F d → MvPolynomial (Fin 2) F) (r : ℕ)
    (hpw : ∀ p ∈ Y, ∀ q ∈ Y, planesAgreeOnInter (T p) (T q) p q)
    (hTdeg : ∀ p ∈ Y, (T p).totalDegree ≤ r)
    {g : MvPolynomial (Fin d) F}
    (hg_twoR : g.totalDegree ≤ 2 * r)
    (hrest : ∀ p ∈ Y, restrictsToPlane g p (T p))
    (hdir_twoR : (((2 * r : ℕ) : ℝ) / (Fintype.card F : ℝ)) <
      eventProb (fun v : Fin d → F => v ∈ cliqueDirections Y)) :
    g.totalDegree ≤ r := by
  classical
  have hreal : RealisesOnCover (coverValue Y T) (cliqueCover Y) g :=
    realisesOnCover_of_restrictsToPlane Y T hpw hrest
  have hdeg_le_twoR_real : (g.totalDegree : ℝ) ≤ ((2 * r : ℕ) : ℝ) := by
    exact_mod_cast hg_twoR
  have hden_nonneg : 0 ≤ (Fintype.card F : ℝ) := by
    exact_mod_cast (Nat.zero_le (Fintype.card F))
  have hdir :
      (g.totalDegree : ℝ) / (Fintype.card F : ℝ)
        < eventProb (fun v : Fin d → F => v ∈ cliqueDirections Y) := by
    exact (div_le_div_of_nonneg_right hdeg_le_twoR_real hden_nonneg).trans_lt hdir_twoR
  exact totalDegree_le_of_realisesOnCover_of_directionProb Y T r hpw hTdeg hreal hdir

/--
**RS97 Lemma 4 — existence with total degree `≤ r` over planes in `F³`.**

Given a clique `Y` of affine planes in `F³`, a pairwise-consistent degree-`≤r`
table `T`, the line hypothesis `hLDL` (the clique's cover value is degree-`≤r` on every
axis-parallel line, from which `reconstructFromLines_spec` builds a realiser), and the counting
hypothesis `hdir` (for every realiser `g` of total degree `≤ 3·r`, the clique's direction pool
exceeds the Schwartz–Zippel vanishing fraction `g.totalDegree/|F|`), there is a global
encoding of total degree `≤ r` restricting to `T` on every plane of `Y`.

The realiser `g0` is produced by `realiser_of_lowDegreeOnLines` (total degree
`≤ 3·r`). The direction-counting input first implies `g0.totalDegree < |F|`;
combined with pointwise agreement on every in-plane line, this proves the line
restrictions of `g0` have degree `≤ r`, and the leading-form descent reduces
the total degree to `≤ r`.
-/
theorem rs97_lemma4_existence_tight
    (Y : Finset (AffPlane F 3)) (T : AffPlane F 3 → MvPolynomial (Fin 2) F) (r : ℕ)
    (hpw : ∀ p ∈ Y, ∀ q ∈ Y, planesAgreeOnInter (T p) (T q) p q)
    (hTdeg : ∀ p ∈ Y, (T p).totalDegree ≤ r)
    (hLDL : LowDegreeOnLines (coverValue Y T) r)
    (hdir : ∀ g : MvPolynomial (Fin 3) F, g.totalDegree ≤ 3 * r →
      RealisesOnCover (coverValue Y T) (cliqueCover Y) g →
      (g.totalDegree : ℝ) / (Fintype.card F : ℝ)
        < eventProb (fun v : Fin 3 → F => v ∈ cliqueDirections Y)) :
    ∃ g : MvPolynomial (Fin 3) F, g.totalDegree ≤ r ∧
      ∀ p ∈ Y, restrictsToPlane g p (T p) := by
  obtain ⟨g, hg, hreal⟩ := realiser_of_lowDegreeOnLines Y T r hLDL
  -- `d = 3`, so the realiser's degree bound is `3 * r`.
  have hg3 : g.totalDegree ≤ 3 * r := hg
  have hbig := hdir g hg3 hreal
  have hlines :=
    realiser_inPlaneLine_lowDegree_of_directionProb Y T r hpw hTdeg hreal hbig
  exact rs97_lemma4_existence_tight_of_realiser_directions Y T r hpw hreal hbig hlines

/-! ### Existence and uniqueness -/

/--
**RS97 Lemma 4 (Interpolation) over planes in `F³`, total degree `≤ r`: existence and
uniqueness.**

Given a pairwise-consistent clique `Y` of planes in `F³` covering more than an
`r/|F|` fraction of `F³`, a local degree-`≤r` table, the axis-line hypothesis
`hLDL`, and the direction-density hypothesis `hdir`, there is a total-degree-`≤ r` encoding
`g` restricting to `T` on every plane of `Y`, and every other such encoding equals `g`.

Existence is `rs97_lemma4_existence_tight`. Uniqueness is `rs97_lemma4_unique` (via
`rs97_lemma4_of_interpolant`), which needs only the coverage threshold
`r/|F| < planeCoverFraction Y`, not `3·r/|F|`.
-/
theorem rs97_lemma4_existsUnique_tight
    (Y : Finset (AffPlane F 3)) (T : AffPlane F 3 → MvPolynomial (Fin 2) F) (r : ℕ)
    (hcover : (r : ℝ) / (Fintype.card F : ℝ) < planeCoverFraction Y)
    (hpw : ∀ p ∈ Y, ∀ q ∈ Y, planesAgreeOnInter (T p) (T q) p q)
    (hTdeg : ∀ p ∈ Y, (T p).totalDegree ≤ r)
    (hLDL : LowDegreeOnLines (coverValue Y T) r)
    (hdir : ∀ g : MvPolynomial (Fin 3) F, g.totalDegree ≤ 3 * r →
      RealisesOnCover (coverValue Y T) (cliqueCover Y) g →
      (g.totalDegree : ℝ) / (Fintype.card F : ℝ)
        < eventProb (fun v : Fin 3 → F => v ∈ cliqueDirections Y)) :
    ∃ g : MvPolynomial (Fin 3) F, g.totalDegree ≤ r ∧
      (∀ p ∈ Y, restrictsToPlane g p (T p)) ∧
      (∀ g' : MvPolynomial (Fin 3) F, g'.totalDegree ≤ r →
        (∀ p ∈ Y, restrictsToPlane g' p (T p)) → g' = g) :=
  rs97_lemma4_of_interpolant Y T r hcover
    (rs97_lemma4_existence_tight Y T r hpw hTdeg hLDL hdir)

end

end
end PCP.RazSafra
