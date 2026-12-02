import Grassmann.Graph.Expansion
import Grassmann.Pseudorandom.Expansion.Lemma27Uniformity

/-!
# Counting and arithmetic support for Lemma 2.7

The proof of Lemma 2.7 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), partitions the step `(b, y)` of the `H` walk into three
events and matches the remaining one with the Grassmann inside mass. This file collects the
ingredients that do not depend on that partition:

* the `b = 0` step is a self-loop (`rankOneStep_zero`);
* the coefficient vectors and the directions range over sets of sizes `2 ^ ell` and `2 ^ k`
  (`card_coeffVector`, `card_ambient`), and the span of an independent tuple has density
  `2 ^ ell / 2 ^ k` (`avg_mem_spanTuple`);
* every Grassmann vertex has an ordered basis (`orderedBasisCount_pos`), so `S*` is nonempty when
  `S` is;
* the `S`-indicator as a function of the underlying subspace (`grStarOfSubmodule`), the form to
  which `sum_rankOneStep_eq_sum_adjacent` is applied;
* the identity `2 ^ (ell-1) · d / (2 ^ ell · 2 ^ k) = (1 - 2^{-ell})(1 - 2^{ell-k})` relating the
  normalization of the `H` walk to the Grassmann degree `d` (`grDegree_normalization`);
* the discarded event (`b ≠ 0`, `y` in the span) `hInsideYMem` and its bound by the density of the
  span (`hInsideYMem_le`).
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V] {ell : ℕ}

/-! ## The self-loop -/

/-- The zero coefficient vector makes the `H`-step a self-loop. -/
@[simp] theorem rankOneStep_zero (x : HVertex (Fin ell) V) (y : V) :
    rankOneStep x y 0 = x := by
  funext i
  simp [rankOneStep]

/-! ## Elementary average manipulations

The three events of Lemma 2.7 are handled as `Finset` partitions of `Probability.avg`, built from
the lemmas below.
-/

/-- Split a uniform average into the contribution of one point and of its complement. -/
theorem avg_split_point {α : Type*} [Fintype α] [DecidableEq α] (a : α) (f : α → ℝ) :
    Probability.avg f = f a / (Fintype.card α : ℝ) +
      Probability.avg (fun z => if z = a then 0 else f z) := by
  have hsplit : ∀ z : α, f z = (if z = a then f z else 0) + (if z = a then 0 else f z) := by
    intro z
    by_cases h : z = a <;> simp [h]
  rw [Probability.avg, Probability.avg, ← add_div]
  congr 1
  rw [Finset.sum_congr rfl fun z _ => hsplit z, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

/-- A uniform average of nonnegative values is nonnegative. -/
theorem avg_nonneg {α : Type*} [Fintype α] [Nonempty α] {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    0 ≤ Probability.avg f := by
  have h := Probability.avg_le_avg (f := fun _ : α => (0 : ℝ)) (g := f) hf
  rwa [Probability.avg_const] at h

/-- An iterated uniform average is a double sum over the product alphabet. -/
theorem avg_avg_eq_sum_div {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    Probability.avg (fun a => Probability.avg (fun b => f a b)) =
      (∑ a, ∑ b, f a b) / ((Fintype.card α : ℝ) * (Fintype.card β : ℝ)) := by
  simp only [Probability.avg, ← Finset.sum_div, div_div]
  rw [mul_comm]

/-! ## Sizes of the sampler alphabets -/

theorem card_coeffVector : Fintype.card (Fin ell → F2) = 2 ^ ell := by
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]

theorem card_ambient [Fintype V] :
    (Fintype.card V : ℝ) = (2 : ℝ) ^ (Module.finrank F2 V) := by
  rw [Module.card_eq_pow_finrank (K := F2), ZMod.card]
  push_cast
  ring

open Boolean
open Classical in
/-- The span of an independent tuple has density `2 ^ ell / 2 ^ k` in the ambient space. -/
theorem avg_mem_spanTuple [Fintype V] {x : HVertex (Fin ell) V} (hx : IndepTuple x) :
    Probability.avg (fun y : V => if y ∈ spanTuple x then (1 : ℝ) else 0) =
      (2 : ℝ) ^ ell / (2 : ℝ) ^ (Module.finrank F2 V) := by
  classical
  have hfilter : ∑ y : V, (if y ∈ spanTuple x then (1 : ℝ) else 0) = (2 : ℝ) ^ ell := by
    rw [← Finset.sum_filter]
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : (Finset.univ.filter fun y : V => y ∈ spanTuple x).card =
        Fintype.card (spanTuple x) := (Fintype.card_subtype _).symm
    rw [hcard, Module.card_eq_pow_finrank (K := F2), ZMod.card, finrank_spanTuple hx]
    push_cast
    ring
  rw [Probability.avg, hfilter, card_ambient]

/-! ## `S*` is nonempty over a nonempty `S` -/

/-- Every Grassmann vertex has an ordered basis, so the number `orderedBasisCount ell` of ordered
bases of an `ℓ`-dimensional subspace is positive. -/
theorem orderedBasisCount_pos [Finite V] (L : GrVertex ell V) : 0 < orderedBasisCount ell := by
  classical
  have : Nonempty (SpanFiber ell (L : Submodule F2 V)) := by
    have hfin : Module.Finite F2 (L : Submodule F2 V) := Module.Finite.of_finite
    let e : Module.Basis (Fin ell) F2 (L : Submodule F2 V) :=
      Module.finBasisOfFinrankEq F2 (L : Submodule F2 V) L.2
    refine ⟨⟨fun i => (e i : V), ?_, ?_⟩⟩
    · exact e.linearIndependent.map' (L : Submodule F2 V).subtype
        (Submodule.ker_subtype _)
    · rw [spanTuple_coe (L := (L : Submodule F2 V)) (fun i => e i), e.span_eq,
        Submodule.map_top, Submodule.range_subtype]
  have hfinite : Finite (SpanFiber ell (L : Submodule F2 V)) := by
    unfold SpanFiber
    infer_instance
  rw [← card_spanFiber_eq_orderedBasisCount L]
  exact Nat.card_pos

/-! ## The `S`-indicator as a function of the subspace -/

open Boolean
open Classical in
/-- The indicator of `S`, as a function of a subspace `M`: `1` if `M` is a member of `S` and `0`
otherwise. This is the weight to which `sum_rankOneStep_eq_sum_adjacent` is applied. -/
def grStarOfSubmodule [Finite V] (S : Finset (GrVertex ell V)) (M : Submodule F2 V) : ℝ :=
  ∑ L : GrVertex ell V, if (L : Submodule F2 V) = M then (if L ∈ S then 1 else 0) else 0

open Boolean
open Classical in
@[simp] theorem grStarOfSubmodule_coe [Finite V] (S : Finset (GrVertex ell V))
    (L : GrVertex ell V) :
    grStarOfSubmodule S (L : Submodule F2 V) = if L ∈ S then 1 else 0 := by
  classical
  rw [grStarOfSubmodule]
  rw [Finset.sum_eq_single L]
  · simp
  · intro L' _ hne
    exact ite_eq_right fun h => hne (Subtype.ext h)
  · intro h
    exact absurd (Finset.mem_univ L) h

theorem grStar_nonneg [Finite V] (S : Finset (GrVertex ell V)) (x : HVertex (Fin ell) V) :
    0 ≤ grStar S x := by
  rcases grStar_boolean S x with h | h <;> simp [h]

theorem grStar_le_one [Finite V] (S : Finset (GrVertex ell V)) (x : HVertex (Fin ell) V) :
    grStar S x ≤ 1 := by
  rcases grStar_boolean S x with h | h <;> simp [h]

theorem grStar_mul_self [Finite V] (S : Finset (GrVertex ell V)) (x : HVertex (Fin ell) V) :
    grStar S x * grStar S x = grStar S x := by
  rcases grStar_boolean S x with h | h <;> simp [h]

/-- On independent tuples the `S*`-indicator only depends on the span. -/
theorem grStar_eq_grStarOfSubmodule [Finite V] (S : Finset (GrVertex ell V))
    {x : HVertex (Fin ell) V} (hx : IndepTuple x) :
    grStar S x = grStarOfSubmodule S (spanTuple x) := by
  classical
  rw [grStar_of_indep S hx, ← grVertexOfIndep_coe hx, grStarOfSubmodule_coe]

/-- Summing the `S`-indicator over the neighbours of `L` counts the edges of `S` at `L`. -/
theorem sum_grStarOfSubmodule_adjacent [Fintype V] [DecidableEq V]
    (S : Finset (GrVertex ell V)) (L : GrVertex ell V) :
    ∑ L' ∈ Finset.univ.filter (GrVertex.Adjacent L),
        grStarOfSubmodule S (L' : Submodule F2 V) =
      ((S.filter (GrVertex.Adjacent L)).card : ℝ) := by
  classical
  rw [Finset.sum_congr rfl fun L' _ => grStarOfSubmodule_coe S L', Finset.sum_ite_mem,
    show (Finset.univ.filter (GrVertex.Adjacent L)) ∩ S = S.filter (GrVertex.Adjacent L) from by
      ext L'; simp [and_comm],
    Finset.sum_const, nsmul_eq_mul, mul_one]

/-! ## The normalization identity -/

theorem two_pow_pred_mul_two (hell : 0 < ell) : (2 : ℝ) ^ (ell - 1) * 2 = (2 : ℝ) ^ ell := by
  rw [← pow_succ]
  congr 1
  omega

/-- The normalization of the `H` walk matches the Grassmann degree: the `(b, y)` step puts mass
`2 ^ (ell-1) / (2 ^ ell · 2 ^ k)` on each Grassmann neighbour, there are `grDegree ell m` of them,
and for `0 < ell` the total is `(1 - 2^{-ell})(1 - 2^ell / 2^{ell+m})`. -/
theorem grDegree_normalization {m : ℕ} (hell : 0 < ell) :
    (2 : ℝ) ^ (ell - 1) * (grDegree ell m : ℝ) / ((2 : ℝ) ^ ell * (2 : ℝ) ^ (ell + m)) =
      (1 - ((2 : ℝ) ^ ell)⁻¹) * (1 - (2 : ℝ) ^ ell / (2 : ℝ) ^ (ell + m)) := by
  have ha : (0 : ℝ) < (2 : ℝ) ^ ell := by positivity
  have hc : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hpred : (2 : ℝ) ^ (ell - 1) = (2 : ℝ) ^ ell / 2 := by
    rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)]
    exact two_pow_pred_mul_two hell
  rw [cast_grDegree, hpred, pow_add, pow_succ]
  field_simp
  ring


section YMem

variable [Fintype V] [DecidableEq V]

/-! ## The `y ∈ L` branch -/

open Boolean
open Classical in
/-- The part of the step that Lemma 2.7 discards: the average over `b ≠ 0` and over directions `y`
in the span of `x` of the `S*`-indicator after the step. -/
def hInsideYMem (S : Finset (GrVertex ell V)) (x : HVertex (Fin ell) V) : ℝ :=
  Probability.avg (fun b : Fin ell → F2 =>
    if b = 0 then 0 else
      Probability.avg (fun y : V => if y ∈ spanTuple x then grStar S (rankOneStep x y b) else 0))

open Boolean
omit [DecidableEq V] in
open Classical in
/-- The nonzero-`b` part of the step splits into the part with `y` outside the span of `x` and
`hInsideYMem`. -/
theorem avg_b_split_y_mem (S : Finset (GrVertex ell V)) (x : HVertex (Fin ell) V) :
    Probability.avg (fun b : Fin ell → F2 =>
        if b = 0 then 0 else Probability.avg (fun y : V => grStar S (rankOneStep x y b))) =
      Probability.avg (fun b : Fin ell → F2 =>
        if b = 0 then 0 else
          Probability.avg (fun y : V => if y ∈ spanTuple x then 0 else grStar S (rankOneStep x y b))) +
        hInsideYMem S x := by
  rw [hInsideYMem, ← Probability.avg_add]
  congr 1
  funext b
  by_cases hb : b = 0
  · simp [hb]
  · rw [ite_eq_right hb, ite_eq_right hb, ite_eq_right hb, ← Probability.avg_add]
    congr 1
    funext y
    by_cases hy : y ∈ spanTuple x <;> simp [hy]

open Boolean
omit [DecidableEq V] in
open Classical in
theorem avg_numer_split_y_mem (S : Finset (GrVertex ell V)) :
    Probability.avg (fun x : HVertex (Fin ell) V =>
        grStar S x * Probability.avg (fun b : Fin ell → F2 =>
          if b = 0 then 0 else Probability.avg (fun y : V => grStar S (rankOneStep x y b)))) =
      Probability.avg (fun x : HVertex (Fin ell) V =>
        grStar S x * Probability.avg (fun b : Fin ell → F2 =>
          if b = 0 then 0 else
            Probability.avg (fun y : V => if y ∈ spanTuple x then 0 else grStar S (rankOneStep x y b)))) +
        Probability.avg (fun x : HVertex (Fin ell) V => grStar S x * hInsideYMem S x) := by
  rw [← Probability.avg_add]
  congr 1
  funext x
  rw [avg_b_split_y_mem, mul_add]

omit [DecidableEq V] in
open Classical in
theorem hInsideYMem_nonneg (S : Finset (GrVertex ell V)) (x : HVertex (Fin ell) V) :
    0 ≤ hInsideYMem S x := by
  refine avg_nonneg fun b => ?_
  by_cases hb : b = 0
  · rw [ite_eq_left hb]
  · rw [ite_eq_right hb]
    refine avg_nonneg fun y => ?_
    by_cases hy : y ∈ spanTuple x
    · rw [ite_eq_left hy]; exact grStar_nonneg S _
    · rw [ite_eq_right hy]

open Boolean
omit [DecidableEq V] in
open Classical in
/-- For an independent tuple `x`, the discarded part `hInsideYMem S x` is at most
`2^ℓ / 2^k`, the density of the span of `x`. -/
theorem hInsideYMem_le (S : Finset (GrVertex ell V)) {x : HVertex (Fin ell) V}
    (hx : IndepTuple x) :
    hInsideYMem S x ≤ (2 : ℝ) ^ ell / (2 : ℝ) ^ (Module.finrank F2 V) := by
  have hmem : Probability.avg (fun y : V => if y ∈ spanTuple x then (1 : ℝ) else 0) =
      (2 : ℝ) ^ ell / (2 : ℝ) ^ (Module.finrank F2 V) := avg_mem_spanTuple hx
  calc hInsideYMem S x
      ≤ Probability.avg (fun _ : Fin ell → F2 =>
          Probability.avg (fun y : V => if y ∈ spanTuple x then (1 : ℝ) else 0)) := by
        refine Probability.avg_le_avg fun b => ?_
        by_cases hb : b = 0
        · rw [ite_eq_left hb, hmem]
          positivity
        · rw [ite_eq_right hb]
          refine Probability.avg_le_avg fun y => ?_
          by_cases hy : y ∈ spanTuple x
          · rw [ite_eq_left hy, ite_eq_left hy]
            exact grStar_le_one S _
          · rw [ite_eq_right hy, ite_eq_right hy]
    _ = (2 : ℝ) ^ ell / (2 : ℝ) ^ (Module.finrank F2 V) := by rw [Probability.avg_const, hmem]

open Boolean
omit [DecidableEq V] in
open Classical in
theorem grStar_mul_hInsideYMem_le (S : Finset (GrVertex ell V)) (x : HVertex (Fin ell) V) :
    grStar S x * hInsideYMem S x ≤
      ((2 : ℝ) ^ ell / (2 : ℝ) ^ (Module.finrank F2 V)) * grStar S x := by
  by_cases hx : IndepTuple x
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hInsideYMem_le S hx) (grStar_nonneg S x)
  · rw [grStar_of_not_indep S hx, zero_mul, mul_zero]


end YMem

end Grassmann.Pseudorandom
