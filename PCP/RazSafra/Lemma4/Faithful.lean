import PCP.RazSafra.Lemma4.Basic

/-!
# Raz–Safra 1997 — Lemma 4 (Interpolation) over concrete planes in `F^d`

This module states RS97 **Lemma 4** over the *concrete* geometry of the paper:
`D = F^d` (the analysis is for `d = 3`), planes are affine 2-flats, and
an *encoding* is a total-degree-`≤r` polynomial `g : F^d → F`.  "`T(p)` is the
restriction of `g` to `p`" means `g`, evaluated on the points of the plane `p`,
reproduces the bivariate table polynomial `T(p)`.

* `AffPlane` — an affine plane `{ base + s·dir₁ + t·dir₂ }` in `F^d`.
* `restrictsToPlane g p Tp` — the pointwise "`Tp` is the restriction of `g` to `p`".
* `rs97_lemma4_unique` — the **"exactly one"** half of Lemma 4:
  if the planes of `Y` cover more than an `r/|F|` fraction of `F^d`, then any two
  degree-`≤r` encodings restricting to `T` on all of `Y` are equal.
* `rs97_lemma4_of_interpolant` — the existence/uniqueness assembly from a
  supplied interpolant, with the geometric **interpolation** step as the
  hypothesis `hinterp` (the existence of a degree-`≤r` polynomial realising the
  per-plane values); the concrete reconstruction is in `PCP.RazSafra.Lemma4.Existence`.

The uniqueness proof reuses the multivariate Schwartz–Zippel rigidity
(`mv_eq_of_agree_prob_gt`) from `PCP.RazSafra.Lemma4.Basic`.
-/

namespace PCP.RazSafra
section

open scoped BigOperators
open Probability (eventProb)

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {d : ℕ}

/-! ### Concrete affine planes in `F^d` -/

/--
**Affine plane** in `F^d = Fin d → F`: the point set
`{ base + s·dir₁ + t·dir₂ : s, t ∈ F }`.  Nondegeneracy (`dir₁, dir₂` linearly
independent) is imposed where the geometry needs it.
-/
structure AffPlane (F : Type*) (d : ℕ) where
  /-- Base point of the plane. -/
  base : Fin d → F
  /-- First direction vector. -/
  dir1 : Fin d → F
  /-- Second direction vector. -/
  dir2 : Fin d → F

/-- The point of the plane at parameters `(s, t) = (st 0, st 1)`. -/
def AffPlane.pointAt (p : AffPlane F d) (st : Fin 2 → F) : Fin d → F :=
  fun i => p.base i + st 0 * p.dir1 i + st 1 * p.dir2 i

/-- Membership: `x` lies on the plane iff it is some `base + s·dir₁ + t·dir₂`. -/
def AffPlane.mem (p : AffPlane F d) (x : Fin d → F) : Prop :=
  ∃ st : Fin 2 → F, p.pointAt st = x

/--
**`Tp` is the restriction of `g` to the plane `p`** (pointwise):
evaluating the global encoding `g` at every point of `p` reproduces the bivariate
table polynomial `Tp` in the plane coordinates.
-/
def restrictsToPlane (g : MvPolynomial (Fin d) F) (p : AffPlane F d)
    (Tp : MvPolynomial (Fin 2) F) : Prop :=
  ∀ st : Fin 2 → F, MvPolynomial.eval (p.pointAt st) g = MvPolynomial.eval st Tp

/-- The fraction of `F^d` covered by the planes of `Y`. -/
def planeCoverFraction (Y : Finset (AffPlane F d)) : ℝ :=
  eventProb (fun x : Fin d → F => ∃ p ∈ Y, AffPlane.mem p x)

/-! ### Uniqueness: the "exactly one" half of Lemma 4 -/

/--
**RS97 Lemma 4 — uniqueness ("exactly one").**

If the planes of `Y` cover more than an `r/|F|` fraction of `F^d`, then any two
degree-`≤r` encodings `g, g'` that both restrict to the table `T` on every plane
of `Y` are equal.

Proof: at every covered point `x = p.pointAt st` (with `p ∈ Y`), both encodings
evaluate to `MvPolynomial.eval st (T p)`, hence agree; so `g` and `g'` agree on
more than an `r/|F|` fraction, and `mv_eq_of_agree_prob_gt` forces `g = g'`.
-/
theorem rs97_lemma4_unique
    (Y : Finset (AffPlane F d)) (T : AffPlane F d → MvPolynomial (Fin 2) F) (r : ℕ)
    (hcover : (r : ℝ) / (Fintype.card F : ℝ) < planeCoverFraction Y)
    {g g' : MvPolynomial (Fin d) F}
    (hg : g.totalDegree ≤ r) (hg' : g'.totalDegree ≤ r)
    (hm : ∀ p ∈ Y, restrictsToPlane g p (T p))
    (hm' : ∀ p ∈ Y, restrictsToPlane g' p (T p)) :
    g = g' := by
  refine mv_eq_of_agree_prob_gt g g' r hg hg' ?_
  refine lt_of_lt_of_le hcover ?_
  unfold planeCoverFraction mvAgreementProb
  refine Probability.eventProb_mono ?_
  intro x hx
  obtain ⟨p, hpY, st, hst⟩ := hx
  have e1 := hm p hpY st
  have e2 := hm' p hpY st
  rw [← hst, e1, e2]

/-! ### Full paper statement (existence + uniqueness)

The existence half is the geometric interpolation of RS97 Lemma 4, which
in dimension `d = 3` reconstructs a global degree-`≤r` polynomial from the
pairwise-consistent plane data.  Here that reconstruction is the
hypothesis `hinterp` (existence of a degree-`≤r` encoding restricting to `T` on
all of `Y`), combined with the uniqueness half to give the paper's
"there exists (exactly one)" conclusion.
-/

/--
**RS97 Lemma 4 assembly from a supplied interpolant — existence + uniqueness.**

Given a clique `Y` of affine planes covering more than an `r/|F|` fraction of
`F^d`, and the geometric interpolation step `hinterp` (a degree-`≤r` encoding
restricting to `T` on every plane of `Y`), there exists **exactly one** such
encoding.
-/
theorem rs97_lemma4_of_interpolant
    (Y : Finset (AffPlane F d)) (T : AffPlane F d → MvPolynomial (Fin 2) F) (r : ℕ)
    (hcover : (r : ℝ) / (Fintype.card F : ℝ) < planeCoverFraction Y)
    (hinterp : ∃ g : MvPolynomial (Fin d) F, g.totalDegree ≤ r ∧
      ∀ p ∈ Y, restrictsToPlane g p (T p)) :
    ∃ g : MvPolynomial (Fin d) F, g.totalDegree ≤ r ∧
      (∀ p ∈ Y, restrictsToPlane g p (T p)) ∧
      (∀ g' : MvPolynomial (Fin d) F, g'.totalDegree ≤ r →
        (∀ p ∈ Y, restrictsToPlane g' p (T p)) → g' = g) := by
  obtain ⟨g, hg, hm⟩ := hinterp
  refine ⟨g, hg, hm, ?_⟩
  intro g' hg' hm'
  exact rs97_lemma4_unique Y T r hcover hg' hg hm' hm

end

end
end PCP.RazSafra
