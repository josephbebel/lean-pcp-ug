import PCP.RazSafra.Lemma4.PlaneReconstruction
import PCP.RazSafra.Lemma4.Faithful
import PCP.RazSafra.Lemma4.PlaneDensity

/-!
# Raz–Safra 1997 — total-degree `≤ r` reconstruction: leading-form directions

This file proves the direction-counting half of the reconstruction step in RS97 (Raz–Safra)
Lemma 4 that bounds the total degree of the global polynomial by `r`. The principle is
*leading-form degree descent*:

> If a polynomial `g` of total degree `D` restricts, along a line in a direction
> `v` where its leading homogeneous form does not vanish, to a univariate
> polynomial of degree `≤ r`, then `D ≤ r`.

The coefficient of `X^D` in `restrictToLine g ℓ` equals the leading form
`homogeneousComponent D g` evaluated at the direction `ℓ.dir`
(`restrictToLine_coeff_totalDegree` in `PCP.RazSafra.Lemma4.PlaneReconstruction`).
Since the leading form is a nonzero homogeneous polynomial of degree `D`
(`homogeneousComponent_totalDegree_ne_zero`), Schwartz–Zippel says it vanishes on
at most a `D/|F|` fraction of directions
(`leadingForm_nonvanishing_prob`). A clique whose available directions exceed
that fraction therefore supplies a *good* direction `v` with
`eval v (leading form) ≠ 0` (`exists_good_direction`), and a line in that
direction with restriction-degree `≤ r` forces `D ≤ r`
(`totalDegree_le_of_good_direction_line`).

Finally `affPlaneDirections` and `cliqueDirections` are the `Finset`s of in-plane line
directions `s·dir₁ + t·dir₂` supplied by a plane and by a clique; an independent plane of
`F³` supplies a `1/|F|` fraction of all directions.
-/

namespace PCP.RazSafra
section

open scoped BigOperators
open Probability (eventProb)

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {d : ℕ}

open Polynomial (C X)
open MvPolynomial (homogeneousComponent)

/-! ### Schwartz–Zippel nonvanishing fraction of a (leading) form -/

/--
**Vanishing fraction of a nonzero polynomial is `≤ totalDegree/|F|`.**

This is a direct repackaging of the multivariate Schwartz–Zippel bound
`PCP.mvPolynomial_zero_eventProb_le_totalDegree_div_card` for directions
`v : Fin d → F`.  Applied to the *leading form* `h = homogeneousComponent D g`
(whose total degree is `≤ D`) it bounds the fraction of directions on which the
leading form vanishes.
-/
theorem leadingForm_vanishing_prob_le
    (h : MvPolynomial (Fin d) F) (hne : h ≠ 0) :
    eventProb (fun v : Fin d → F => MvPolynomial.eval v h = 0)
      ≤ (h.totalDegree : ℝ) / (Fintype.card F : ℝ) :=
  PCP.mvPolynomial_zero_eventProb_le_totalDegree_div_card h hne

/--
**Nonvanishing fraction of a nonzero polynomial is `≥ 1 - totalDegree/|F|`.**

The complementary form: the fraction of directions `v` at which a nonzero
polynomial `h` (for instance a leading form of degree `D`) does *not* vanish is at
least `1 - totalDegree(h)/|F|`.
-/
theorem leadingForm_nonvanishing_prob
    (h : MvPolynomial (Fin d) F) (hne : h ≠ 0) :
    1 - (h.totalDegree : ℝ) / (Fintype.card F : ℝ)
      ≤ eventProb (fun v : Fin d → F => MvPolynomial.eval v h ≠ 0) := by
  classical
  -- The nonvanishing event is the complement of the vanishing event.
  have hsum :
      eventProb (fun v : Fin d → F => MvPolynomial.eval v h = 0)
        + eventProb (fun v : Fin d → F => MvPolynomial.eval v h ≠ 0) = 1 := by
    unfold eventProb Probability.avg
    rw [← add_div]
    have hcard : (0 : ℝ) < (Fintype.card (Fin d → F) : ℝ) := by
      have := Fintype.card_pos (α := Fin d → F)
      exact_mod_cast this
    rw [div_eq_one_iff_eq (ne_of_gt hcard)]
    rw [← Finset.sum_add_distrib, ← Finset.card_univ, Finset.cast_card]
    apply Finset.sum_congr rfl
    intro v _
    by_cases hv : MvPolynomial.eval v h = 0 <;> simp [hv]
  have hvan := leadingForm_vanishing_prob_le h hne
  linarith

/-! ### The degree descent: a good direction forces total degree `≤ r` -/

omit [Fintype F] [DecidableEq F] in
/--
**A leading-form-nonvanishing direction realises the full degree.**

If the leading form of `g` does not vanish at the direction `ℓ.dir`, then the
restriction `restrictToLine g ℓ` has univariate degree exactly `g.totalDegree`
(the top coefficient `restrictToLine_coeff_totalDegree` is nonzero, and the
restriction's degree is always `≤ g.totalDegree`).
-/
theorem restrictToLine_natDegree_eq_totalDegree
    (g : MvPolynomial (Fin d) F) (ℓ : AffLine F d)
    (hv : MvPolynomial.eval ℓ.dir (homogeneousComponent g.totalDegree g) ≠ 0) :
    (restrictToLine g ℓ).natDegree = g.totalDegree := by
  exact le_antisymm (restrictToLine_natDegree_le g ℓ)
    (restrictToLine_natDegree_ge g ℓ hv)

omit [Fintype F] [DecidableEq F] in
/--
**Degree descent.**

If `g`'s leading form does not vanish at `ℓ.dir`, and the restriction of `g` to
the line `ℓ` has degree `≤ r`, then `g.totalDegree ≤ r`. This converts a degree-`≤ r`
plane (hence line) restriction into a global total-degree bound `r`.
-/
theorem totalDegree_le_of_good_direction_line
    (g : MvPolynomial (Fin d) F) (ℓ : AffLine F d) (r : ℕ)
    (hv : MvPolynomial.eval ℓ.dir (homogeneousComponent g.totalDegree g) ≠ 0)
    (hdeg : (restrictToLine g ℓ).natDegree ≤ r) :
    g.totalDegree ≤ r :=
  totalDegree_le_of_restrictToLine_natDegree_le g ℓ r hv hdeg

/-! ### A large set of available directions contains a good one -/

/--
**Existence of a good direction (Schwartz–Zippel counting).**

Let `V : Finset (Fin d → F)` be a set of *available* directions, and let `h` be a
nonzero polynomial (for instance the leading form of `g`). If
`h.totalDegree / |F| < eventProb (· ∈ V)`, then some available direction `v ∈ V` has
`eval v h ≠ 0`: the vanishing set has probability `≤ h.totalDegree/|F|`, so it cannot contain
all of `V`.
-/
theorem exists_good_direction
    (h : MvPolynomial (Fin d) F) (hne : h ≠ 0) (V : Finset (Fin d → F))
    (hbig : (h.totalDegree : ℝ) / (Fintype.card F : ℝ)
      < eventProb (fun v : Fin d → F => v ∈ V)) :
    ∃ v ∈ V, MvPolynomial.eval v h ≠ 0 := by
  classical
  by_contra hcon
  simp only [not_exists, not_and, not_not] at hcon
  -- Then every available direction is a zero of `h`, so `V` is a subset of the
  -- vanishing set, whose probability is `≤ h.totalDegree/|F|`.
  have hsub : eventProb (fun v : Fin d → F => v ∈ V)
      ≤ eventProb (fun v : Fin d → F => MvPolynomial.eval v h = 0) := by
    refine Probability.eventProb_mono ?_
    intro v hvV
    exact hcon v hvV
  have hvan := leadingForm_vanishing_prob_le h hne
  linarith

/-! ### Directions supplied by an affine plane of the clique -/

/--
**In-plane line direction.**  Through its base, an affine plane `p` (with
direction vectors `dir1, dir2`) contains, for each pair `(s, t)`, the line in
direction `s · dir1 + t · dir2`.  This is the direction vector of that line.
-/
def AffPlane.lineDir (p : AffPlane F d) (s t : F) : Fin d → F :=
  fun i => s * p.dir1 i + t * p.dir2 i

omit [Fintype F] [DecidableEq F] in
/--
**The in-plane line lies in the plane.**  The affine line through `p.base` in
direction `p.lineDir s t` has all its points on the plane `p`: the point at
parameter `u` is `p.pointAt (u·s, u·t)`.
-/
theorem AffPlane.lineDir_mem (p : AffPlane F d) (s t : F) (u : F) :
    p.mem (fun i => p.base i + u * p.lineDir s t i) := by
  refine ⟨![u * s, u * t], ?_⟩
  funext i
  simp only [AffPlane.pointAt, AffPlane.lineDir, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

omit [Fintype F] [DecidableEq F] in
/--
For an independent plane chart, the only zero in-plane direction is the zero
coordinate direction.  This is the coefficient-level form of linear
independence used in direction counting.
-/
theorem AffPlane.lineDir_eq_zero_iff_of_indep
    (p : AffPlane F d) (hp : p.Indep) (s t : F) :
    p.lineDir s t = 0 ↔ s = 0 ∧ t = 0 := by
  constructor
  · intro hzero
    have hcomb : ∀ i : Fin d, s * p.dir1 i + t * p.dir2 i = 0 := by
      intro i
      have hi := congrFun hzero i
      simpa [AffPlane.lineDir] using hi
    exact hp s t hcomb
  · rintro ⟨hs, ht⟩
    ext i
    simp [AffPlane.lineDir, hs, ht]

omit [Fintype F] [DecidableEq F] in
/--
An independent plane chart gives an injective map from plane-coordinate
directions `(s,t)` to ambient in-plane directions `s·dir₁+t·dir₂`.
-/
theorem AffPlane.lineDir_injective_of_indep
    (p : AffPlane F d) (hp : p.Indep) :
    Function.Injective (fun st : F × F => p.lineDir st.1 st.2) := by
  intro st su hdir
  have hzero : p.lineDir (st.1 - su.1) (st.2 - su.2) = 0 := by
    ext i
    have hi := congrFun hdir i
    have hi' : st.1 * p.dir1 i + st.2 * p.dir2 i =
        su.1 * p.dir1 i + su.2 * p.dir2 i := by
      simpa [AffPlane.lineDir] using hi
    simp only [AffPlane.lineDir]
    calc
      (st.1 - su.1) * p.dir1 i + (st.2 - su.2) * p.dir2 i
          = (st.1 * p.dir1 i + st.2 * p.dir2 i) -
              (su.1 * p.dir1 i + su.2 * p.dir2 i) := by ring
      _ = 0 := by rw [hi']; ring
  have hcoeff := (p.lineDir_eq_zero_iff_of_indep hp _ _).mp hzero
  exact Prod.ext (sub_eq_zero.mp hcoeff.1) (sub_eq_zero.mp hcoeff.2)

/--
**Directions supplied by a plane.**  The `Finset` of in-plane line directions
`s · dir1 + t · dir2` of a plane `p`, ranging over all parameter pairs
`(s, t) ∈ F × F`.  A clique of planes supplies the union of these sets, the pool
of *available directions* fed to `exists_good_direction`.
-/
noncomputable def affPlaneDirections (p : AffPlane F d) : Finset (Fin d → F) :=
  (Finset.univ : Finset (F × F)).image (fun st => p.lineDir st.1 st.2)

/--
**Directions of a clique.**  The union, over the planes of a clique `Y`, of their
in-plane line directions — the pool of available directions for the leading-form
descent.
-/
noncomputable def cliqueDirections (Y : Finset (AffPlane F d)) : Finset (Fin d → F) :=
  Y.biUnion affPlaneDirections

/-- Membership in `affPlaneDirections`: a direction is `p.lineDir s t` for some
`(s, t)`. -/
@[simp] theorem mem_affPlaneDirections (p : AffPlane F d) (v : Fin d → F) :
    v ∈ affPlaneDirections p ↔ ∃ s t : F, p.lineDir s t = v := by
  classical
  simp only [affPlaneDirections, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]

/-- Membership in `cliqueDirections`: a direction is an in-plane direction of some
plane of the clique. -/
theorem mem_cliqueDirections (Y : Finset (AffPlane F d)) (v : Fin d → F) :
    v ∈ cliqueDirections Y ↔ ∃ p ∈ Y, ∃ s t : F, p.lineDir s t = v := by
  classical
  simp only [cliqueDirections, Finset.mem_biUnion, mem_affPlaneDirections]

/--
An independent plane contributes exactly `|F|²` distinct ambient directions to
the clique direction pool.
-/
theorem affPlaneDirections_card_eq_of_indep
    (p : AffPlane F d) (hp : p.Indep) :
    (affPlaneDirections p).card = Fintype.card F ^ 2 := by
  classical
  unfold affPlaneDirections
  rw [Finset.card_image_of_injective]
  · simp [Fintype.card_prod, pow_two]
  · intro st su hdir
    exact p.lineDir_injective_of_indep hp hdir

/--
In `F³`, the in-plane direction set of one independent plane has probability
`1 / |F|` inside the full ambient direction space.
-/
theorem eventProb_affPlaneDirections_eq_inv_card_of_indep
    (p : AffPlane F 3) (hp : p.Indep) :
    eventProb (fun v : Fin 3 → F => v ∈ affPlaneDirections p) =
      1 / (Fintype.card F : ℝ) := by
  classical
  have hcard := affPlaneDirections_card_eq_of_indep p hp
  have hprob := Probability.eventProb_mem_finset (affPlaneDirections p)
  rw [hprob, hcard]
  have hspace : Fintype.card (Fin 3 → F) = Fintype.card F ^ 3 := by
    simp
  rw [hspace]
  have hFpos : (0 : ℝ) < (Fintype.card F : ℝ) := by
    have := Fintype.card_pos (α := F)
    exact_mod_cast this
  have hFne : (Fintype.card F : ℝ) ≠ 0 := ne_of_gt hFpos
  norm_num [Nat.cast_pow]
  field_simp [hFne]

end

end
end PCP.RazSafra
