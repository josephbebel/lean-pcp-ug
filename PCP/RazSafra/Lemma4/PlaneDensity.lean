import PCP.RazSafra.Lemma4.Faithful

/-!
# Raz–Safra 1997 — plane density ⇒ point coverage (counting piece of Lemma 4)

The uniqueness half of RS97 (Raz–Safra) Lemma 4 (`rs97_lemma4_unique`) uses the
*point-coverage* hypothesis `r/|F| < planeCoverFraction Y`. The paper instead
states a *plane-density* hypothesis `|Y| > α⁺·|S₂|` (the clique `Y` is more than
an `α⁺` fraction of all planes). This file relates the two.

The argument is combinatorial:

* `AffPlane.points`: the `Finset` of points of a plane, the image of `pointAt`
  over `(Fin 2 → F)`. Its cardinality is `≤ |F|²`, with equality when the two
  direction vectors are linearly independent (`points_card_le`,
  `points_card_eq_of_indep`).
* `planeCoverFraction_eq_biUnion`: the covered set is `Y.biUnion AffPlane.points`,
  and `planeCoverFraction Y = |⋃ p∈Y, points p| / |F^d|`.
* `biUnion_points_card_ge_of_multiplicity_le`: if no point lies on more than `k` planes of
  `Y`, the planes cover at least `|Y|·|F|²/k` points (exactly `|Y|·|F|²` for a disjoint family,
  `biUnion_points_card_eq_of_disjoint`).
* `planeDensity_imp_cover`: a lower bound `m` on the number of covered points with
  `r/|F| < m/|F^d|` yields the coverage hypothesis `r/|F| < planeCoverFraction Y`;
  `planeDensity_imp_cover_multiplicity` and `planeDensity_imp_cover_disjoint` do the same with
  `m = |Y|·|F|²/k` (multiplicity at most `k`) and `m = |Y|·|F|²` (a disjoint family).

In `planeDensity_imp_cover` the covered-point count `m` is a hypothesis; this file does not
derive it, or a multiplicity bound, from the paper's clique density `|Y| > α⁺|S₂|`.
-/

namespace PCP.RazSafra
section

open scoped BigOperators
open Probability (eventProb)

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {d : ℕ}

/-! ### The point set of an affine plane -/

/--
The `Finset` of points of the affine plane `p`: the image of the parametrisation
`pointAt` over all parameter pairs `(s, t) ∈ F²`.
-/
def AffPlane.points [DecidableEq (Fin d → F)] (p : AffPlane F d) :
    Finset (Fin d → F) :=
  Finset.univ.image (fun st : Fin 2 → F => p.pointAt st)

omit [DecidableEq F] in
/-- `x` is in `p.points` iff `x` lies on the plane (`AffPlane.mem`). -/
theorem AffPlane.mem_points [DecidableEq (Fin d → F)] (p : AffPlane F d)
    (x : Fin d → F) :
    x ∈ p.points ↔ AffPlane.mem p x := by
  classical
  unfold AffPlane.points AffPlane.mem
  simp only [Finset.mem_image, Finset.mem_univ, true_and]

omit [DecidableEq F] in
/--
A plane has at most `|F|²` points: it is the image of the `|F|²`-element
parameter set `(Fin 2 → F)`.
-/
theorem AffPlane.points_card_le [DecidableEq (Fin d → F)] (p : AffPlane F d) :
    p.points.card ≤ Fintype.card F ^ 2 := by
  classical
  unfold AffPlane.points
  calc
    (Finset.univ.image (fun st : Fin 2 → F => p.pointAt st)).card
        ≤ (Finset.univ : Finset (Fin 2 → F)).card := Finset.card_image_le
    _ = Fintype.card (Fin 2 → F) := by rw [Finset.card_univ]
    _ = Fintype.card F ^ 2 := by
          rw [Fintype.card_fun]
          simp [Fintype.card_fin]

/--
**Nondegeneracy** of an affine plane: the two direction vectors are linearly
independent (no nontrivial `F`-combination vanishes), i.e. `dir₁, dir₂` span a
2-dimensional direction space.
-/
def AffPlane.Indep (p : AffPlane F d) : Prop :=
  ∀ a b : F, (∀ i, a * p.dir1 i + b * p.dir2 i = 0) → a = 0 ∧ b = 0

omit [Fintype F] [DecidableEq F] in
/--
For a nondegenerate plane, the parametrisation `pointAt` is injective: distinct
parameter pairs give distinct points.
-/
theorem AffPlane.pointAt_injective_of_indep (p : AffPlane F d) (hp : p.Indep) :
    Function.Injective p.pointAt := by
  intro st st' hst
  -- From `pointAt st = pointAt st'`, the difference combination vanishes.
  have hcomb : ∀ i, (st 0 - st' 0) * p.dir1 i + (st 1 - st' 1) * p.dir2 i = 0 := by
    intro i
    have := congrArg (fun f => f i) hst
    simp only [AffPlane.pointAt] at this
    ring_nf
    ring_nf at this
    linear_combination this
  obtain ⟨h0, h1⟩ := hp _ _ hcomb
  funext j
  fin_cases j
  · have : st 0 = st' 0 := by linear_combination h0
    simpa using this
  · have : st 1 = st' 1 := by linear_combination h1
    simpa using this

omit [DecidableEq F] in
/--
A nondegenerate plane has **exactly** `|F|²` points.
-/
theorem AffPlane.points_card_eq_of_indep [DecidableEq (Fin d → F)]
    (p : AffPlane F d) (hp : p.Indep) :
    p.points.card = Fintype.card F ^ 2 := by
  classical
  unfold AffPlane.points
  rw [Finset.card_image_of_injective _ (p.pointAt_injective_of_indep hp)]
  rw [Finset.card_univ, Fintype.card_fun]
  simp [Fintype.card_fin]

/-! ### Coverage fraction as a cardinality ratio -/

omit [DecidableEq F] in
/--
The set of points covered by the clique `Y` is the union of the plane point
sets, and the coverage fraction is its cardinality over `|F^d|`.
-/
theorem planeCoverFraction_eq_biUnion [DecidableEq (Fin d → F)]
    (Y : Finset (AffPlane F d)) :
    planeCoverFraction Y =
      ((Y.biUnion AffPlane.points).card : ℝ) /
        (Fintype.card (Fin d → F) : ℝ) := by
  classical
  unfold planeCoverFraction
  have hev :
      (fun x : Fin d → F => ∃ p ∈ Y, AffPlane.mem p x) =
        (fun x : Fin d → F => x ∈ Y.biUnion AffPlane.points) := by
    funext x
    apply propext
    constructor
    · rintro ⟨p, hpY, hx⟩
      rw [Finset.mem_biUnion]
      exact ⟨p, hpY, (AffPlane.mem_points p x).2 hx⟩
    · intro hx
      rw [Finset.mem_biUnion] at hx
      obtain ⟨p, hpY, hx⟩ := hx
      exact ⟨p, hpY, (AffPlane.mem_points p x).1 hx⟩
  rw [hev]
  exact Probability.eventProb_mem_finset (Y.biUnion AffPlane.points)

omit [DecidableEq F] in
/--
Lower bound on the coverage fraction by any lower bound `m` on the number of
covered points.
-/
theorem planeCoverFraction_ge [DecidableEq (Fin d → F)]
    (Y : Finset (AffPlane F d)) {m : ℕ}
    (hm : m ≤ (Y.biUnion AffPlane.points).card) :
    (m : ℝ) / (Fintype.card (Fin d → F) : ℝ) ≤ planeCoverFraction Y := by
  classical
  rw [planeCoverFraction_eq_biUnion]
  have hcard_pos : (0 : ℝ) ≤ (Fintype.card (Fin d → F) : ℝ) := by
    exact_mod_cast Nat.zero_le _
  exact div_le_div_of_nonneg_right (by exact_mod_cast hm) hcard_pos

/-! ### Exact covered-point count for a disjoint family -/

omit [DecidableEq F] in
/--
If the planes of `Y` are pairwise point-disjoint and each nondegenerate, then the
number of covered points is exactly `|Y| · |F|²`.

For a pairwise disjoint family the union cardinality is the sum of the per-plane counts
(`Finset.card_biUnion`), each `= |F|²` by `points_card_eq_of_indep`.
-/
theorem biUnion_points_card_eq_of_disjoint [DecidableEq (Fin d → F)]
    (Y : Finset (AffPlane F d))
    (hindep : ∀ p ∈ Y, p.Indep)
    (hdisj : (Y : Set (AffPlane F d)).PairwiseDisjoint AffPlane.points) :
    (Y.biUnion AffPlane.points).card = Y.card * Fintype.card F ^ 2 := by
  classical
  rw [Finset.card_biUnion (fun p hp q hq hpq => hdisj hp hq hpq)]
  rw [Finset.sum_congr rfl (fun p hp => p.points_card_eq_of_indep (hindep p hp))]
  rw [Finset.sum_const, smul_eq_mul]

/-! ### Bounded-multiplicity incidence count (the general overlapping case) -/

omit [DecidableEq F] in
/--
**Covered-point lower bound under bounded multiplicity.**

If each of the `|Y|` nondegenerate planes carries exactly `|F|²` points and no
point of `F^d` lies on more than `k` planes of `Y` (with `0 < k`), then the
number of *distinct* covered points is at least `|Y| · |F|² / k`, in the form
`|Y| · |F|² ≤ k · |⋃ p∈Y, points p|`.

This is the incidence double-counting step: the
total incidence count `∑_{p∈Y} |points p|` equals
`∑_{x ∈ biUnion} #{p∈Y : x ∈ points p}` (swap the order of summation over the
incidence relation), and each fiber multiplicity is `≤ k`, while each
`|points p| = |F|²` by `points_card_eq_of_indep`.
-/
theorem biUnion_points_card_ge_of_multiplicity_le [DecidableEq (Fin d → F)]
    (Y : Finset (AffPlane F d)) (k : ℕ) (_hk : 0 < k)
    (hindep : ∀ p ∈ Y, p.Indep)
    (hmult : ∀ x : Fin d → F,
      (Y.filter (fun p => x ∈ p.points)).card ≤ k) :
    Y.card * Fintype.card F ^ 2 ≤ k * (Y.biUnion AffPlane.points).card := by
  classical
  set U := Y.biUnion AffPlane.points with hU
  -- Total incidence count `I := ∑_{p∈Y} |points p|`.
  -- Step 1: `I = |Y|·|F|²` (each plane carries exactly `|F|²` points).
  have hI_eq : (∑ p ∈ Y, (p.points).card) = Y.card * Fintype.card F ^ 2 := by
    rw [Finset.sum_congr rfl
      (fun p hp => p.points_card_eq_of_indep (hindep p hp))]
    rw [Finset.sum_const, smul_eq_mul]
  -- Step 2: rewrite each `|points p|` as a sum of indicators over `U`
  -- (`points p ⊆ U`), then swap the two finite sums.
  have hsubset : ∀ p ∈ Y, p.points ⊆ U := by
    intro p hp x hx
    rw [hU, Finset.mem_biUnion]
    exact ⟨p, hp, hx⟩
  have hcard_as_sum : ∀ p ∈ Y,
      (p.points).card = ∑ x ∈ U, (if x ∈ p.points then 1 else 0) := by
    intro p hp
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (hsubset p hp)]
    simp
  have hI_swap :
      (∑ p ∈ Y, (p.points).card)
        = ∑ x ∈ U, (Y.filter (fun p => x ∈ p.points)).card := by
    rw [Finset.sum_congr rfl hcard_as_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _hx
    rw [Finset.card_filter]
  -- Step 3: each fiber `≤ k`, so the incidence sum `≤ k·|U|`.
  have hI_le : (∑ p ∈ Y, (p.points).card) ≤ k * U.card := by
    rw [hI_swap]
    calc
      (∑ x ∈ U, (Y.filter (fun p => x ∈ p.points)).card)
          ≤ ∑ _x ∈ U, k :=
            Finset.sum_le_sum (fun x _hx => hmult x)
      _ = k * U.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  rw [← hI_eq]
  exact hI_le

omit [DecidableEq F] in
/--
**Plane density ⇒ point coverage (general overlapping case).**

If each plane of `Y` is nondegenerate, no point lies on more than `k > 0` planes,
and the density bound `r/|F| < |Y|·|F|² / (k·|F^d|)` holds (the paper's
`|Y| > α⁺|S₂|` translated through the per-plane size and multiplicity), then the
coverage hypothesis `r/|F| < planeCoverFraction Y` holds.

The covered-point count goes through `biUnion_points_card_ge_of_multiplicity_le`.
-/
theorem planeDensity_imp_cover_multiplicity [DecidableEq (Fin d → F)]
    (Y : Finset (AffPlane F d)) (r k : ℕ) (hk : 0 < k)
    (hindep : ∀ p ∈ Y, p.Indep)
    (hmult : ∀ x : Fin d → F,
      (Y.filter (fun p => x ∈ p.points)).card ≤ k)
    (hcount :
      (r : ℝ) / (Fintype.card F : ℝ) <
        ((Y.card * Fintype.card F ^ 2 : ℕ) : ℝ) /
          ((k : ℝ) * (Fintype.card (Fin d → F) : ℝ))) :
    (r : ℝ) / (Fintype.card F : ℝ) < planeCoverFraction Y := by
  classical
  have hge := biUnion_points_card_ge_of_multiplicity_le Y k hk hindep hmult
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hcov := planeCoverFraction_ge Y (le_refl (Y.biUnion AffPlane.points).card)
  refine lt_of_lt_of_le hcount (le_trans ?_ hcov)
  -- `|Y|·|F|² / (k·|F^d|) ≤ |biUnion| / |F^d|`.
  have hdomR : (0 : ℝ) ≤ (Fintype.card (Fin d → F) : ℝ) := by
    exact_mod_cast Nat.zero_le _
  have hbiR : ((Y.card * Fintype.card F ^ 2 : ℕ) : ℝ) ≤
      (k : ℝ) * ((Y.biUnion AffPlane.points).card : ℝ) := by
    have h := hge
    push_cast
    exact_mod_cast h
  rcases eq_or_lt_of_le hdomR with hdom | hdom
  · -- degenerate `d`-domain of card zero: both fractions are `_ / 0 = 0`
    rw [← hdom]
    simp
  · -- `a/(k·D) ≤ (k·b)/(k·D) = b/D`, using `a ≤ k·b` and `0 < k·D`.
    have hkD : (0 : ℝ) < (k : ℝ) * (Fintype.card (Fin d → F) : ℝ) :=
      mul_pos hkR hdom
    calc
      ((Y.card * Fintype.card F ^ 2 : ℕ) : ℝ) /
            ((k : ℝ) * (Fintype.card (Fin d → F) : ℝ))
          ≤ ((k : ℝ) * ((Y.biUnion AffPlane.points).card : ℝ)) /
              ((k : ℝ) * (Fintype.card (Fin d → F) : ℝ)) :=
            div_le_div_of_nonneg_right hbiR (le_of_lt hkD)
      _ = ((Y.biUnion AffPlane.points).card : ℝ) /
              (Fintype.card (Fin d → F) : ℝ) := by
            rw [mul_div_mul_left _ _ (ne_of_gt hkR)]

/-! ### Density ⇒ coverage -/

omit [DecidableEq F] in
/--
**Plane density ⇒ point coverage (disjoint case).**

If the planes of `Y` are pairwise point-disjoint and nondegenerate, and
`r · |F^d| < |Y| · |F|² · |F|` (i.e. `r/|F| < |Y|·|F|²/|F^d|`), then the coverage
hypothesis `r/|F| < planeCoverFraction Y` holds.  The covered-point count is
exact (`|Y|·|F|²`) in this case.
-/
theorem planeDensity_imp_cover_disjoint [DecidableEq (Fin d → F)]
    (Y : Finset (AffPlane F d)) (r : ℕ)
    (hindep : ∀ p ∈ Y, p.Indep)
    (hdisj : (Y : Set (AffPlane F d)).PairwiseDisjoint AffPlane.points)
    (hcount :
      (r : ℝ) / (Fintype.card F : ℝ) <
        ((Y.card * Fintype.card F ^ 2 : ℕ) : ℝ) /
          (Fintype.card (Fin d → F) : ℝ)) :
    (r : ℝ) / (Fintype.card F : ℝ) < planeCoverFraction Y := by
  refine lt_of_lt_of_le hcount ?_
  refine planeCoverFraction_ge Y ?_
  rw [biUnion_points_card_eq_of_disjoint Y hindep hdisj]

omit [DecidableEq F] in
/--
**Plane density ⇒ point coverage.**

If the planes of `Y` cover at least `m` distinct points and
`r·|F^d| < m·|F|` (equivalently `r/|F| < m/|F^d|`), then the coverage hypothesis
`r/|F| < planeCoverFraction Y` used by `rs97_lemma4_unique` holds.

The hypothesis `hpoints` (a lower bound on the number of covered points) is the
incidence-geometric content of the paper's `|Y| > α⁺|S₂|` density bound: a clique
of many pairwise line-consistent planes covers many distinct points.
-/
theorem planeDensity_imp_cover [DecidableEq (Fin d → F)]
    (Y : Finset (AffPlane F d)) (r m : ℕ)
    (hpoints : m ≤ (Y.biUnion AffPlane.points).card)
    (hcount :
      (r : ℝ) / (Fintype.card F : ℝ) <
        (m : ℝ) / (Fintype.card (Fin d → F) : ℝ)) :
    (r : ℝ) / (Fintype.card F : ℝ) < planeCoverFraction Y :=
  lt_of_lt_of_le hcount (planeCoverFraction_ge Y hpoints)

end

end
end PCP.RazSafra
