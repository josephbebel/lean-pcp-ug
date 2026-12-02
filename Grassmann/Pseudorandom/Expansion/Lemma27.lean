import Grassmann.Pseudorandom.Expansion.SpectralStep
import Grassmann.Pseudorandom.Expansion.Lemma27Support

/-!
# Lemma 2.7 of Khot–Minzer–Safra

Lemma 2.7 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), compares the expansion of a set `S` of `ℓ`-dimensional subspaces of
`V = F₂^k` in the Grassmann graph with the expansion of the set `S*` of ordered bases of members
of `S` in the `H` walk:

> `|Φ(S*) - Φ(S)| ≤ 2^{-ℓ} + 2 · 2^{ℓ-k}`.

The proof splits the step of the `H` walk twice. With probability `2^{-ℓ}` the coefficient vector
`b` is zero and the step is a self-loop, contributing `2^{-ℓ}` to the inside mass
(`hGraphInsideMass_grStar_split_b_zero`). For `b ≠ 0`, the direction `y` lies in the current span
with probability at most `2^{ℓ-k}`, and this event is bounded by its probability
(`hGraphInsideMass_grStar_split_y_mem`). On the remaining event, `b ≠ 0` and `y` outside the span,
the step is a uniform Grassmann edge by `sum_rankOneStep_eq_sum_adjacent`, so it gives back
`grInsideMass` (`grInsideMass_eq_of_star`). The main result is `lemma27`.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V] {ell : ℕ}

section Lemma27

variable [Fintype V] [DecidableEq V]

/-- The inside mass of the `H` walk restricted to steps with nonzero coefficient vector `b`. -/
def hGraphInsideMassNonzeroB (F : HVertex (Fin ell) V → ℝ) : ℝ :=
  Probability.avg (fun x : HVertex (Fin ell) V =>
      F x * Probability.avg (fun b : Fin ell → F2 =>
        if b = 0 then 0 else Probability.avg (fun y : V => F (rankOneStep x y b)))) /
    Probability.avg F

open Boolean
open Classical in
/-- The inside mass of the `H` walk restricted to steps with `b ≠ 0` and direction `y` outside the
span of the current tuple. -/
def hGraphInsideMassNonzeroBOutside (F : HVertex (Fin ell) V → ℝ) : ℝ :=
  Probability.avg (fun x : HVertex (Fin ell) V =>
      F x * Probability.avg (fun b : Fin ell → F2 =>
        if b = 0 then 0 else
          Probability.avg (fun y : V => if y ∈ spanTuple x then 0 else F (rankOneStep x y b)))) /
    Probability.avg F

/-- `S*` has positive density as soon as `S` is nonempty. -/
theorem avg_grStar_pos {S : Finset (GrVertex ell V)} (hS : S.Nonempty) :
    0 < Probability.avg (grStar S) := by
  obtain ⟨L, hL⟩ := hS
  rw [avg_grStar]
  refine div_pos (mul_pos ?_ ?_) ?_
  · exact_mod_cast orderedBasisCount_pos L
  · exact_mod_cast Finset.card_pos.2 ⟨L, hL⟩
  · exact_mod_cast Fintype.card_pos

/-! ## The `b = 0` self-loop branch -/

omit [DecidableEq V] in
/-- The `b = 0` term of the `H` transition operator is the self-loop `F x`. -/
theorem hOperator_split_b_zero (F : HVertex (Fin ell) V → ℝ) (x : HVertex (Fin ell) V) :
    HOperator F x =
      ((2 : ℝ) ^ ell)⁻¹ * F x +
        Probability.avg (fun b : Fin ell → F2 =>
          if b = 0 then 0 else Probability.avg (fun y : V => F (rankOneStep x y b))) := by
  rw [HOperator, avg_split_point (0 : Fin ell → F2)]
  congr 1
  rw [show (fun y : V => F (rankOneStep x y 0)) = (fun _ : V => F x) from
      funext fun y => by rw [rankOneStep_zero], Probability.avg_const, card_coeffVector]
  push_cast
  ring

omit [DecidableEq V] in
/-- **The `b = 0` split of the numerator (paper display (1)).** -/
theorem avg_numer_split_b_zero (S : Finset (GrVertex ell V)) :
    Probability.avg (fun x : HVertex (Fin ell) V => grStar S x * HOperator (grStar S) x) =
      ((2 : ℝ) ^ ell)⁻¹ * Probability.avg (grStar S) +
        Probability.avg (fun x : HVertex (Fin ell) V =>
          grStar S x * Probability.avg (fun b : Fin ell → F2 =>
            if b = 0 then 0 else Probability.avg (fun y : V => grStar S (rankOneStep x y b)))) := by
  rw [← Probability.avg_mul_left, ← Probability.avg_add]
  congr 1
  funext x
  rw [hOperator_split_b_zero, mul_add, ← mul_assoc, mul_comm (grStar S x) (((2 : ℝ) ^ ell)⁻¹),
    mul_assoc, grStar_mul_self]

/-- **The `b = 0` split (paper display (1)).**  The zero coefficient vector makes the step a
self-loop, so it contributes exactly `2^{-ℓ}` to the inside mass. -/
theorem hGraphInsideMass_grStar_split_b_zero {S : Finset (GrVertex ell V)} (hS : S.Nonempty) :
    hGraphInsideMass (grStar S) =
      ((2 : ℝ) ^ ell)⁻¹ + hGraphInsideMassNonzeroB (grStar S) := by
  have hD : Probability.avg (grStar S) ≠ 0 := ne_of_gt (avg_grStar_pos hS)
  rw [hGraphInsideMass, hGraphInsideMassNonzeroB, avg_numer_split_b_zero, add_div,
    mul_div_assoc, div_self hD, mul_one]

/-- The `y ∈ span` split: discarding the steps whose direction lies in the current span changes the
nonzero-`b` inside mass by at most `2^ℓ / 2^k`, where `k = dim V`. -/
theorem hGraphInsideMass_grStar_split_y_mem {S : Finset (GrVertex ell V)} (hS : S.Nonempty) :
    |hGraphInsideMassNonzeroB (grStar S) - hGraphInsideMassNonzeroBOutside (grStar S)| ≤
      (2 : ℝ) ^ ell / (2 : ℝ) ^ (Module.finrank F2 V) := by
  classical
  have hDpos := avg_grStar_pos hS
  have hlow : 0 ≤ Probability.avg (fun x : HVertex (Fin ell) V => grStar S x * hInsideYMem S x) :=
    avg_nonneg fun x => mul_nonneg (grStar_nonneg S x) (hInsideYMem_nonneg S x)
  have hhigh : Probability.avg (fun x : HVertex (Fin ell) V => grStar S x * hInsideYMem S x) ≤
      ((2 : ℝ) ^ ell / (2 : ℝ) ^ (Module.finrank F2 V)) * Probability.avg (grStar S) := by
    calc Probability.avg (fun x : HVertex (Fin ell) V => grStar S x * hInsideYMem S x)
        ≤ Probability.avg (fun x : HVertex (Fin ell) V =>
            ((2 : ℝ) ^ ell / (2 : ℝ) ^ (Module.finrank F2 V)) * grStar S x) :=
          Probability.avg_le_avg fun x => grStar_mul_hInsideYMem_le S x
      _ = _ := Probability.avg_mul_left _ _
  rw [hGraphInsideMassNonzeroB, hGraphInsideMassNonzeroBOutside, div_sub_div_same,
    avg_numer_split_y_mem, add_sub_cancel_left, abs_of_nonneg (div_nonneg hlow hDpos.le),
    div_le_iff₀ hDpos]
  exact hhigh

/-! ## The surviving branch is a uniform Grassmann edge -/

open Classical in
/-- The number of neighbours of `L` in `S` if `L ∈ S`, and `0` otherwise. -/
def grEdgeWeight (S : Finset (GrVertex ell V)) (L : GrVertex ell V) : ℝ :=
  (if L ∈ S then 1 else 0) * ((S.filter (GrVertex.Adjacent L)).card : ℝ)

omit [DecidableEq V] in
open Classical in
theorem sum_grEdgeWeight (S : Finset (GrVertex ell V)) :
    ∑ L : GrVertex ell V, grEdgeWeight S L = (grInsideCount S : ℝ) := by
  classical
  have hterm : ∀ L : GrVertex ell V, grEdgeWeight S L =
      if L ∈ S then ((S.filter (GrVertex.Adjacent L)).card : ℝ) else 0 := by
    intro L
    by_cases h : L ∈ S <;> simp [grEdgeWeight, h]
  rw [Finset.sum_congr rfl fun L _ => hterm L, Finset.sum_ite_mem, Finset.univ_inter,
    grInsideCount]
  push_cast
  rfl

open Boolean
open Classical in
/-- The surviving `b ≠ 0`, `y ∉ L` sampler, evaluated at an independent tuple: it is the
uniform Grassmann edge measure at `Span x`. -/
theorem avg_b_outside_of_indep (hell : 0 < ell) (S : Finset (GrVertex ell V))
    {x : HVertex (Fin ell) V} (hx : IndepTuple x) :
    Probability.avg (fun b : Fin ell → F2 =>
        if b = 0 then 0 else
          Probability.avg (fun y : V =>
            if y ∈ spanTuple x then 0 else grStar S (rankOneStep x y b))) =
      ((2 : ℝ) ^ ell * (2 : ℝ) ^ (Module.finrank F2 V))⁻¹ *
        ((2 : ℝ) ^ (ell - 1) *
          ((S.filter (GrVertex.Adjacent (grVertexOfIndep hx))).card : ℝ)) := by
  classical
  have hstep : ∀ (b : Fin ell → F2) (y : V),
      (if b = 0 then (0 : ℝ) else
          if y ∈ spanTuple x then 0 else grStar S (rankOneStep x y b)) =
        (if b ≠ 0 ∧ y ∉ spanTuple x then
          grStarOfSubmodule S (spanTuple (rankOneStep x y b)) else 0) := by
    intro b y
    by_cases hb : b = 0
    · simp [hb]
    · by_cases hy : y ∈ spanTuple x
      · simp [hb, hy]
      · rw [ite_eq_right hb, ite_eq_right hy, ite_eq_left ⟨hb, hy⟩,
          grStar_eq_grStarOfSubmodule S (indepTuple_rankOneStep hx hy b)]
  have hpush : Probability.avg (fun b : Fin ell → F2 =>
        if b = 0 then 0 else
          Probability.avg (fun y : V =>
            if y ∈ spanTuple x then 0 else grStar S (rankOneStep x y b))) =
      Probability.avg (fun b : Fin ell → F2 => Probability.avg (fun y : V =>
        if b = 0 then (0 : ℝ) else
          if y ∈ spanTuple x then 0 else grStar S (rankOneStep x y b))) := by
    congr 1
    funext b
    by_cases hb : b = 0
    · simp [hb, Probability.avg_const]
    · simp only [ite_eq_right hb]
  rw [hpush, avg_avg_eq_sum_div,
    Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun y _ => hstep b y,
    sum_rankOneStep_eq_sum_adjacent hell hx (grStarOfSubmodule S),
    sum_grStarOfSubmodule_adjacent, card_coeffVector, card_ambient]
  push_cast
  ring

open Boolean
open Classical in
/-- The surviving branch of the numerator, in closed form. -/
theorem avg_numer_outside (hell : 0 < ell) (S : Finset (GrVertex ell V)) :
    Probability.avg (fun x : HVertex (Fin ell) V =>
        grStar S x * Probability.avg (fun b : Fin ell → F2 =>
          if b = 0 then 0 else
            Probability.avg (fun y : V =>
              if y ∈ spanTuple x then 0 else grStar S (rankOneStep x y b)))) =
      ((2 : ℝ) ^ ell * (2 : ℝ) ^ (Module.finrank F2 V))⁻¹ * (2 : ℝ) ^ (ell - 1) *
        ((orderedBasisCount ell : ℝ) * (grInsideCount S : ℝ) /
          (Fintype.card (HVertex (Fin ell) V) : ℝ)) := by
  classical
  have hpt : ∀ x : HVertex (Fin ell) V,
      grStar S x * Probability.avg (fun b : Fin ell → F2 =>
          if b = 0 then 0 else
            Probability.avg (fun y : V =>
              if y ∈ spanTuple x then 0 else grStar S (rankOneStep x y b))) =
        (((2 : ℝ) ^ ell * (2 : ℝ) ^ (Module.finrank F2 V))⁻¹ * (2 : ℝ) ^ (ell - 1)) *
          grPullback (grEdgeWeight S) x := by
    intro x
    by_cases hx : IndepTuple x
    · rw [avg_b_outside_of_indep hell S hx, grPullback_of_indep (grEdgeWeight S) hx,
        grStar_of_indep S hx, grEdgeWeight]
      ring
    · rw [grStar_of_not_indep S hx, grPullback_of_not_indep _ hx, zero_mul, mul_zero]
  rw [Probability.avg, Finset.sum_congr rfl fun x _ => hpt x, ← Finset.mul_sum, sum_grPullback,
    sum_grEdgeWeight]
  ring

/-- For `dim V = ℓ + m` with `ℓ, m > 0` and `S` nonempty, the inside mass of `S*` over steps with
`b ≠ 0` and `y` outside the span equals `(1 - 2^{-ℓ}) (1 - 2^ℓ/2^k)` times the Grassmann inside mass
of `S`: on this event the step is a uniform Grassmann edge. -/
theorem grInsideMass_eq_of_star {m : ℕ} (hk : Module.finrank F2 V = ell + m) (hell : 0 < ell)
    (hm : 0 < m) {S : Finset (GrVertex ell V)} (hS : S.Nonempty) :
    hGraphInsideMassNonzeroBOutside (grStar S) =
      (1 - ((2 : ℝ) ^ ell)⁻¹) * (1 - (2 : ℝ) ^ ell / (2 : ℝ) ^ (Module.finrank F2 V)) *
        grInsideMass m S := by
  classical
  obtain ⟨L₀, hL₀⟩ := hS
  have hobc : (orderedBasisCount ell : ℝ) ≠ 0 := by
    exact_mod_cast (orderedBasisCount_pos L₀).ne'
  have hN : (Fintype.card (HVertex (Fin ell) V) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hcard : (S.card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.2 ⟨L₀, hL₀⟩).ne'
  have hd : ((grDegree ell m : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (grDegree_pos hell hm).ne'
  have hnorm := grDegree_normalization (ell := ell) (m := m) hell
  rw [hGraphInsideMassNonzeroBOutside, avg_numer_outside hell, avg_grStar, grInsideMass, hk,
    ← hnorm]
  field_simp

/-! ## Assembly -/

omit [DecidableEq V] in
/-- For `S = ∅` the indicator of `S*` is identically zero, so its `H` inside mass is `0/0 = 0`
(and its expansion is `1`, matching `grExpansion_empty`). -/
theorem hGraphInsideMass_grStar_empty :
    hGraphInsideMass (grStar (∅ : Finset (GrVertex ell V))) = 0 := by
  classical
  have h0 : grStar (∅ : Finset (GrVertex ell V)) = fun _ => 0 := by
    funext x
    by_cases hx : IndepTuple x
    · rw [grStar_of_indep _ hx]
      simp
    · exact grStar_of_not_indep _ hx
  rw [hGraphInsideMass, h0]
  simp [Probability.avg, HOperator]

/-- The arithmetic of Lemma 2.7: if `0 ≤ t`, `0 ≤ e ≤ 1`, `0 ≤ bb ≤ 1` and
`|nb - (1 - t)(1 - e) bb| ≤ e`, then `|(1 - (t + nb)) - (1 - bb)| ≤ t + 2e`. -/
theorem lemma27_abs_bound {t e nb bb : ℝ} (ht : 0 ≤ t) (he : 0 ≤ e) (he1 : e ≤ 1)
    (hb0 : 0 ≤ bb) (hb1 : bb ≤ 1) (hd : |nb - (1 - t) * (1 - e) * bb| ≤ e) :
    |(1 - (t + nb)) - (1 - bb)| ≤ t + 2 * e := by
  rw [abs_le] at hd ⊢
  obtain ⟨h1, h2⟩ := hd
  have hte : 0 ≤ t + e - t * e := by nlinarith [mul_nonneg ht (sub_nonneg.2 he1)]
  constructor
  · nlinarith [mul_nonneg hb0 hte]
  · nlinarith [mul_nonneg (sub_nonneg.2 hb1) hte, mul_nonneg ht he]

/-- Lemma 2.7 of TR18-006: if `dim V = ℓ + m` with `ℓ, m > 0`, then for every set `S` of
`ℓ`-dimensional subspaces, `|Φ_H(S*) - Φ(S)| ≤ 2^{-ℓ} + 2 · 2^ℓ / 2^{dim V}`, where `Φ_H` is the
expansion in the `H` walk and `Φ` the expansion in the Grassmann graph. -/
theorem lemma27 {m : ℕ} (hk : Module.finrank F2 V = ell + m) (hell : 0 < ell) (hm : 0 < m)
    (S : Finset (GrVertex ell V)) :
    |hGraphExpansion (grStar S) - grExpansion m S| ≤
      ((2 : ℝ) ^ ell)⁻¹ + 2 * ((2 : ℝ) ^ ell / (2 : ℝ) ^ (Module.finrank F2 V)) := by
  have he : (0 : ℝ) ≤ (2 : ℝ) ^ ell / (2 : ℝ) ^ (Module.finrank F2 V) := by positivity
  rcases S.eq_empty_or_nonempty with rfl | hS
  · rw [hGraphExpansion, hGraphInsideMass_grStar_empty, grExpansion_empty]
    have ht : (0 : ℝ) ≤ ((2 : ℝ) ^ ell)⁻¹ := by positivity
    simp only [sub_zero, sub_self, abs_zero]
    linarith
  · have he1 : (2 : ℝ) ^ ell / (2 : ℝ) ^ (Module.finrank F2 V) ≤ 1 := by
      rw [hk, div_le_one (by positivity)]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hsplit := hGraphInsideMass_grStar_split_b_zero hS
    have hdiff := hGraphInsideMass_grStar_split_y_mem hS
    rw [grInsideMass_eq_of_star hk hell hm hS] at hdiff
    rw [hGraphExpansion, grExpansion, hsplit]
    exact lemma27_abs_bound (by positivity) he he1 (grInsideMass_nonneg m S)
      (grInsideMass_le_one hk S) hdiff

end Lemma27

end Grassmann.Pseudorandom
