import Mathlib
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Probability.Average.Lemmas
-- `Slice.YoungBasis.Basic` makes `Classical.propDecidable` a global instance; modules importing
-- this one (for example `UniqueGames.BKS.GrassmannTest.AgrWithTransport`) rely on that instance
-- being in scope.
import Slice.YoungBasis.Basic
import UniqueGames.AffinePatch.LinearF2
import UniqueGames.GrassmannAgreement.Concrete.FiniteFunctionals
import UniqueGames.GrassmannAgreement.Plane.DecodeEvalF2

/-!
# Projection-core compression over `F₂`

This file proves a compression step for affine cosets of dual functionals over `F₂`. The
mathematical setting is the following.

Let `X` be a finite `F₂`-vector space (the ambient dual), let `U ≤ X` be a subspace, and let
`f0 : X` be a fixed offset.  The global affine coset is `Γ = f0 + U`.  For a finite family of
patches indexed by `ι`, each patch `W` has a linear projection `res W : X →ₗ[F₂] P W`, and the
local image `Q W = (res W).map U` satisfies `dim (Q W) ≤ k`.

Sampling `k` independent uniform vectors `u₁,…,u_k ∈ U`, their images under `res W` span `Q W`
with probability `≥ 1/4` (`spanFraction_ge_quarter`).  Taking `t = ⌈1/η⌉ + 1` independent cores
`Λ_j = f0 + span(uⱼ₁,…,uⱼ_k)` and taking their union yields a global list `Λ` with `|Λ| ≤ M·t`
and per-patch miss probability `≤ (3/4)^t ≤ η`.  An averaging argument then produces a
deterministic `Λ` with non-cover mass `≤ η`.

## Main results

* `card_spanning_eq_prod`: the number of `k`-tuples spanning a `d`-dimensional `F₂`-space is
  `∏_{i<d} (2^k - 2^i)`;
* `spanFraction_ge_quarter`: over `F₂`, `k` uniform vectors in a space of dimension `≤ k` span it
  with probability at least `1/4`;
* `exists_cover_sel`: if each patch is covered by at least a quarter of the cores, some choice
  of `t` cores leaves at most a `(3/4)^t` fraction of patches uncovered;
* `projectionCore_exists_cover`: a list of size `≤ M·(⌈1/η⌉ + 1)` covering all but an
  `η`-fraction of patches.

The last two are stated abstractly, with the cover predicate and the family of candidate cores as
parameters.
-/

namespace UniqueGames
section

namespace ConstantRegime.AffineProjectionQuotientEdge

/--
For `n ≥ 3`, `(3/4)^(n+1) ≤ 1/n`, by induction on `n`: multiplying the bound by `3/4` stays below
`1/(n+1)` once `n ≥ 3`.
-/
theorem three_fourths_pow_succ_le_inv_nat_of_three_le
    {n : ℕ} (hn : 3 ≤ n) :
    ((3 : ℝ) / 4) ^ (n + 1) ≤ 1 / (n : ℝ) := by
  refine Nat.le_induction ?base ?step n hn
  · norm_num
  · intro n hn ih
    have hratio : (1 / (n : ℝ)) * ((3 : ℝ) / 4) ≤ 1 / ((n + 1 : ℕ) : ℝ) := by
      have hn_pos : (0 : ℝ) < n := by
        exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 3) hn)
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hn_real : (3 : ℝ) ≤ n := by
        exact_mod_cast hn
      have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by
        norm_num
      field_simp [hn_pos.ne', hn1_pos.ne']
      rw [hcast] at *
      nlinarith
    calc
      ((3 : ℝ) / 4) ^ ((n + 1 : ℕ) + 1)
          = ((3 : ℝ) / 4) ^ (n + 1) * ((3 : ℝ) / 4) := by
            rw [pow_succ]
      _ ≤ (1 / (n : ℝ)) * ((3 : ℝ) / 4) := by
            exact mul_le_mul_of_nonneg_right ih (by norm_num)
      _ ≤ 1 / ((n + 1 : ℕ) : ℝ) := hratio

/--
For every positive natural `n`, `(3/4)^(n+1) ≤ 1/n`.

The cases `n = 1, 2` are checked numerically; the case `n ≥ 3` is
`three_fourths_pow_succ_le_inv_nat_of_three_le`.
-/
theorem three_fourths_pow_succ_le_inv_nat
    {n : ℕ} (hn : 1 ≤ n) :
    ((3 : ℝ) / 4) ^ (n + 1) ≤ 1 / (n : ℝ) := by
  by_cases h1 : n = 1
  · subst n
    norm_num
  by_cases h2 : n = 2
  · subst n
    norm_num
  have hn3 : 3 ≤ n := by omega
  exact three_fourths_pow_succ_le_inv_nat_of_three_le hn3

/--
With `t = ⌈1/η⌉ + 1` and `0 < η ≤ 1`, `(3/4)^t ≤ η`. This is the number of cores used in
`projectionCore_exists_cover`.
-/
theorem three_fourths_pow_ceil_inv_add_one_le
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    ((3 : ℝ) / 4) ^ (Nat.ceil (1 / η) + 1) ≤ η := by
  let n : ℕ := Nat.ceil (1 / η)
  have hceil : 1 / η ≤ (n : ℝ) := by
    simpa [n] using Nat.le_ceil (1 / η)
  have hone_le_inv : (1 : ℝ) ≤ 1 / η := by
    have := one_div_le_one_div_of_le hη0 hη1
    simpa using this
  have hn1 : 1 ≤ n := by
    have hn1_real : (1 : ℝ) ≤ n := le_trans hone_le_inv hceil
    exact_mod_cast hn1_real
  have hceil_pos : (0 : ℝ) < 1 / η := one_div_pos.mpr hη0
  have hinv_le : 1 / (n : ℝ) ≤ η := by
    have h := one_div_le_one_div_of_le hceil_pos hceil
    have hη_ne : η ≠ 0 := ne_of_gt hη0
    simpa [one_div, hη_ne] using h
  exact le_trans (three_fourths_pow_succ_le_inv_nat hn1) hinv_le

end ConstantRegime.AffineProjectionQuotientEdge

namespace ProjectionCore
open UniqueGames.ConstantRegime
open Boolean

open scoped BigOperators

noncomputable section

local instance instFactNatPrimeTwo_projectionCore : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance instNeZeroTwo_projectionCore : NeZero 2 := ⟨by decide⟩

/--
The fraction of `k`-tuples of vectors in a finite `F₂`-space `Q` whose span is all of `Q`.

This is the finite, counting model of "the probability that `k` independent uniform vectors in
`Q` span `Q`".  The sample space is `Fin k → Q` with the uniform counting measure.
-/
def spanFraction (Q : Type*) [AddCommGroup Q] [Module F2 Q] [Fintype Q] [DecidableEq Q]
    (k : ℕ) : ℝ :=
  ((Finset.univ.filter
      (fun v : Fin k → Q => Submodule.span F2 (Set.range v) = ⊤)).card : ℝ) /
    ((Fintype.card Q : ℝ) ^ k)

/-! ## The binary spanning-probability product bound (≥ 1/4) -/

section ProductBound

/--
Weierstrass-type lower bound: for factors in `[0,1]`, the product is at least `1` minus the sum.
-/
theorem one_sub_sum_le_prod_one_sub
    (s : Finset ℕ) (x : ℕ → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1) :
    1 - ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 - x i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have hxa := hx a (Finset.mem_insert_self a s)
      have hih : 1 - ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 - x i) := by
        apply ih
        intro i hi
        exact hx i (Finset.mem_insert_of_mem hi)
      -- (1 - x a)(P) ≥ (1 - x a)(1 - Σ) ≥ 1 - x a - Σ
      have h1 : (1 - x a) * (1 - ∑ i ∈ s, x i) ≤ (1 - x a) * ∏ i ∈ s, (1 - x i) := by
        apply mul_le_mul_of_nonneg_left hih
        linarith [hxa.2]
      have hsum_nonneg : 0 ≤ ∑ i ∈ s, x i := by
        apply Finset.sum_nonneg
        intro i hi
        exact (hx i (Finset.mem_insert_of_mem hi)).1
      have h2 : 1 - (x a + ∑ i ∈ s, x i) ≤ (1 - x a) * (1 - ∑ i ∈ s, x i) := by
        nlinarith [hxa.1, hxa.2, hsum_nonneg]
      calc 1 - (x a + ∑ i ∈ s, x i)
          ≤ (1 - x a) * (1 - ∑ i ∈ s, x i) := h2
        _ ≤ (1 - x a) * ∏ i ∈ s, (1 - x i) := h1

/-- The geometric series `∑_{m<k} (1/2)^m ≤ 2`. -/
theorem geom_half_sum_le_two (k : ℕ) :
    ∑ m ∈ Finset.range k, ((1 : ℝ) / 2) ^ m ≤ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ]
      have hpow_nonneg : 0 ≤ ((1 : ℝ) / 2) ^ k := by positivity
      have hpow_le : ((1 : ℝ) / 2) ^ k ≤ 1 := by
        apply pow_le_one₀ <;> norm_num
      -- closed form of the geometric sum
      have hclosed : ∀ n : ℕ,
          ∑ m ∈ Finset.range n, ((1 : ℝ) / 2) ^ m = 2 - 2 * ((1 : ℝ) / 2) ^ n := by
        intro n
        induction n with
        | zero => simp
        | succ n ihn =>
            rw [Finset.sum_range_succ, ihn]
            ring
      rw [hclosed]
      have : 0 ≤ ((1 : ℝ) / 2) ^ (k + 1) := by positivity
      linarith

/-- The tail sum `∑_{m<k} (1/2)^{m+2} ≤ 1/2`. -/
theorem tail_half_sum_le_half (k : ℕ) :
    ∑ m ∈ Finset.range k, ((1 : ℝ) / 2) ^ (m + 2) ≤ 1 / 2 := by
  have hfactor :
      ∑ m ∈ Finset.range k, ((1 : ℝ) / 2) ^ (m + 2) =
        ((1 : ℝ) / 4) * ∑ m ∈ Finset.range k, ((1 : ℝ) / 2) ^ m := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [pow_add]
    ring
  rw [hfactor]
  have := geom_half_sum_le_two k
  linarith

/--
Offset binary spanning-probability product: for any base exponent offset `c`,
`1/4 ≤ ∏_{j<d} (1 - (1/2)^{c+1+j})`.

This bounds the probability that `k` uniform vectors in a binary space of dimension `d ≤ k` span
it (the exponents in the incremental-dimension product run from `c+1 = k-d+1` up to `k`, i.e.
`c = k - d`).  The proof peels the first factor `1 - (1/2)^{c+1} ≥ 1/2` and applies the
Weierstrass product bound to the tail, whose correction sum `∑_{j≥1}(1/2)^{c+1+j} ≤ 1/2`.
-/
theorem offset_binary_span_prod_ge_quarter (c d : ℕ) :
    (1 : ℝ) / 4 ≤ ∏ j ∈ Finset.range d, (1 - ((1 : ℝ) / 2) ^ (c + 1 + j)) := by
  classical
  cases d with
  | zero => norm_num
  | succ d =>
      -- peel the j = 0 factor
      rw [Finset.prod_range_succ']
      have hfirst_ge : (1 : ℝ) / 2 ≤ (1 - ((1 : ℝ) / 2) ^ (c + 1 + 0)) := by
        have : ((1 : ℝ) / 2) ^ (c + 1 + 0) ≤ ((1 : ℝ) / 2) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        simp only [pow_one] at this
        linarith
      have htail :
          (1 : ℝ) / 2 ≤ ∏ j ∈ Finset.range d, (1 - ((1 : ℝ) / 2) ^ (c + 1 + (j + 1))) := by
        have hweier :
            1 - ∑ j ∈ Finset.range d, ((1 : ℝ) / 2) ^ (c + 1 + (j + 1)) ≤
              ∏ j ∈ Finset.range d, (1 - ((1 : ℝ) / 2) ^ (c + 1 + (j + 1))) := by
          apply one_sub_sum_le_prod_one_sub
          intro j _
          refine ⟨by positivity, ?_⟩
          have : ((1 : ℝ) / 2) ^ (c + 1 + (j + 1)) ≤ ((1 : ℝ) / 2) ^ 0 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          simpa using this
        have htailsum :
            ∑ j ∈ Finset.range d, ((1 : ℝ) / 2) ^ (c + 1 + (j + 1)) ≤ 1 / 2 := by
          refine le_trans ?_ (tail_half_sum_le_half d)
          apply Finset.sum_le_sum
          intro j _
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        linarith
      have hprod_nonneg :
          0 ≤ ∏ j ∈ Finset.range d, (1 - ((1 : ℝ) / 2) ^ (c + 1 + (j + 1))) := by
        apply Finset.prod_nonneg
        intro j _
        have : ((1 : ℝ) / 2) ^ (c + 1 + (j + 1)) ≤ 1 :=
          pow_le_one₀ (by norm_num) (by norm_num)
        linarith
      nlinarith [htail, hfirst_ge, hprod_nonneg]

/--
The spanning-probability product in the form arising from the incremental dimension argument:
`∏_{i<d} (1 - (1/2)^{k-i})` with `d ≤ k`.

Reindexing `i ↦ d-1-i` (`Finset.prod_range_reflect`) turns the exponents `k-i` (running over
`{k-d+1,…,k}`) into `c+1+j` with `c = k-d`, reducing to `offset_binary_span_prod_ge_quarter`.
-/
theorem prod_one_sub_half_pow_sub_ge_quarter {d k : ℕ} (hdk : d ≤ k) :
    (1 : ℝ) / 4 ≤ ∏ i ∈ Finset.range d, (1 - ((1 : ℝ) / 2) ^ (k - i)) := by
  classical
  have hreflect :
      (∏ i ∈ Finset.range d, (1 - ((1 : ℝ) / 2) ^ (k - i))) =
        ∏ j ∈ Finset.range d, (1 - ((1 : ℝ) / 2) ^ ((k - d) + 1 + j)) := by
    rw [← Finset.prod_range_reflect (fun i => (1 - ((1 : ℝ) / 2) ^ (k - i))) d]
    refine Finset.prod_congr rfl (fun j hj => ?_)
    rw [Finset.mem_range] at hj
    congr 2
    omega
  rw [hreflect]
  exact offset_binary_span_prod_ge_quarter (k - d) d

end ProductBound

/-! ## The exact spanning count via duality and linear independence -/

section SpanCount

variable {Q : Type*} [AddCommGroup Q] [Module F2 Q] [Fintype Q] [DecidableEq Q]

omit [DecidableEq Q] in
/--
Reflexivity round-trip: for a finite-dimensional `F₂`-space, conjugating the double-dual of a map
`f : (Fin k → F₂) →ₗ Q` back by the evaluation isomorphisms recovers `f`.  This is the inverse law
making `f ↦ f.dualMap` a bijection of `Hom`-spaces.
-/
theorem evalEquiv_dualMap_dualMap_eq {k : ℕ} (f : (Fin k → F2) →ₗ[F2] Q) :
    (Module.evalEquiv F2 Q).symm.toLinearMap ∘ₗ f.dualMap.dualMap ∘ₗ
        (Module.evalEquiv F2 (Fin k → F2)).toLinearMap = f := by
  ext x
  have hn := DFunLike.congr_fun (Module.Dual.eval_naturality (R := F2) f)
    ((LinearMap.single F2 (fun _ => F2) x) 1)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Module.evalEquiv_apply] at hn ⊢
  rw [hn]
  rw [← Module.evalEquiv_apply, LinearEquiv.symm_apply_apply]

omit [DecidableEq Q] in
/--
Right inverse law: dualising the conjugated double-dual of `h : Q* →ₗ (Fin k → F₂)*` recovers `h`.
-/
theorem dualMap_evalEquiv_dualMap_eq {k : ℕ}
    (h : Module.Dual F2 Q →ₗ[F2] Module.Dual F2 (Fin k → F2)) :
    ((Module.evalEquiv F2 Q).symm.toLinearMap ∘ₗ h.dualMap ∘ₗ
        (Module.evalEquiv F2 (Fin k → F2)).toLinearMap).dualMap = h := by
  ext g x
  simp only [LinearMap.dualMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    Module.apply_evalEquiv_symm_apply, Module.evalEquiv_apply, Module.Dual.eval_apply]

/--
The dual-transpose bijection between surjective maps `(Fin k → F₂) →ₗ Q` and injective maps
`Q* →ₗ (Fin k → F₂)*`.
-/
noncomputable def surjEquivInjDual (k : ℕ) :
    {f : (Fin k → F2) →ₗ[F2] Q // Function.Surjective f} ≃
      {h : Module.Dual F2 Q →ₗ[F2] Module.Dual F2 (Fin k → F2) // Function.Injective h} where
  toFun f := ⟨f.1.dualMap, LinearMap.dualMap_injective_of_surjective f.2⟩
  invFun h := ⟨(Module.evalEquiv F2 Q).symm.toLinearMap ∘ₗ h.1.dualMap ∘ₗ
      (Module.evalEquiv F2 (Fin k → F2)).toLinearMap, by
        rw [← LinearMap.dualMap_injective_iff, dualMap_evalEquiv_dualMap_eq]
        exact h.2⟩
  left_inv f := by
    apply Subtype.ext
    exact evalEquiv_dualMap_dualMap_eq f.1
  right_inv h := by
    apply Subtype.ext
    exact dualMap_evalEquiv_dualMap_eq h.1

/--
Injective maps out of the dual `Q*` (dimension `d`) into the dual `(Fin k → F₂)*` are in bijection
with linearly independent `d`-tuples in `(Fin k → F₂)*`, via a fixed basis of `Q*`.
-/
noncomputable def injDualEquivLinearIndependent
    (b : Module.Basis (Fin (Module.finrank F2 (Module.Dual F2 Q))) F2 (Module.Dual F2 Q))
    (k : ℕ) :
    {h : Module.Dual F2 Q →ₗ[F2] Module.Dual F2 (Fin k → F2) // Function.Injective h} ≃
      {v : Fin (Module.finrank F2 (Module.Dual F2 Q)) → Module.Dual F2 (Fin k → F2) //
        LinearIndependent F2 v} := by
  refine (b.constr F2 (M' := Module.Dual F2 (Fin k → F2))).toEquiv.symm.subtypeEquiv ?_
  intro h
  -- the tuple `(b.constr).symm h` is `fun i => h (b i)`
  have hsymm : ((b.constr F2).toEquiv.symm h) = fun i => h (b i) := by
    funext i
    rw [LinearEquiv.coe_toEquiv_symm]
    rfl
  rw [hsymm]
  -- `h` injective ↔ the tuple `fun i => h (b i)` is linearly independent
  constructor
  · intro hinj
    have hcomp : (fun i => h (b i)) = ⇑h ∘ ⇑b := rfl
    rw [hcomp]
    exact LinearIndependent.map' b.linearIndependent h (LinearMap.ker_eq_bot.mpr hinj)
  · intro hv
    have hinj := Module.Basis.injective_constr_of_linearIndependent b
      (R₂ := F2) (v := fun i => h (b i)) hv
    have hconstr : b.constr F2 (fun i => h (b i)) = h := by
      apply b.ext; intro i; rw [Module.Basis.constr_basis]
    rwa [hconstr] at hinj

omit [DecidableEq Q] in
/--
The exact integer count of spanning `k`-tuples over `F₂`: the number of `k`-tuples in `Q`
(dimension `d`) whose range spans `Q` equals `∏_{i<d} (2^k - 2^i)`.

Proof: spanning `k`-tuples ↔ surjective maps `(Fin k → F₂) →ₗ Q` (`Module.piEquiv`) ↔ injective
maps `Q* →ₗ (Fin k → F₂)*` (dual-transpose bijection) ↔ linearly independent `d`-tuples in the
`k`-dimensional dual `(Fin k → F₂)*` (basis of `Q*`), whose count is `card_linearIndependent`.
-/
theorem card_spanning_eq_prod {k : ℕ} (hk : Module.finrank F2 Q ≤ k) :
    (Finset.univ.filter (fun v : Fin k → Q => Submodule.span F2 (Set.range v) = ⊤)).card =
      ∏ i : Fin (Module.finrank F2 Q), (2 ^ k - 2 ^ (i : ℕ)) := by
  classical
  -- (1) filter.card = Nat.card of the spanning subtype
  have hfilter :
      (Finset.univ.filter (fun v : Fin k → Q => Submodule.span F2 (Set.range v) = ⊤)).card =
        Nat.card {v : Fin k → Q // Submodule.span F2 (Set.range v) = ⊤} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hfilter]
  -- (2) spanning tuples ≃ surjective maps
  have hspanSurj :
      {v : Fin k → Q // Submodule.span F2 (Set.range v) = ⊤} ≃
        {f : (Fin k → F2) →ₗ[F2] Q // Function.Surjective f} :=
    (Module.piEquiv (Fin k) F2 Q).toEquiv.subtypeEquiv (fun v => by
      simp only [LinearEquiv.coe_toEquiv]
      rw [Module.surjective_piEquiv_apply_iff])
  -- basis of the dual
  let b := Module.finBasis F2 (Module.Dual F2 Q)
  -- (3) chain the bijections
  have hchain :
      {v : Fin k → Q // Submodule.span F2 (Set.range v) = ⊤} ≃
        {v : Fin (Module.finrank F2 (Module.Dual F2 Q)) → Module.Dual F2 (Fin k → F2) //
          LinearIndependent F2 v} :=
    hspanSurj.trans ((surjEquivInjDual k).trans (injDualEquivLinearIndependent b k))
  rw [Nat.card_congr hchain]
  -- (4) apply card_linearIndependent in the dual (dim k)
  have hdimDual : Module.finrank F2 (Module.Dual F2 (Fin k → F2)) = k := by
    rw [Subspace.dual_finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hd' : Module.finrank F2 (Module.Dual F2 Q) = Module.finrank F2 Q :=
    Subspace.dual_finrank_eq
  have hle : Module.finrank F2 (Module.Dual F2 Q) ≤
      Module.finrank F2 (Module.Dual F2 (Fin k → F2)) := by rw [hdimDual, hd']; exact hk
  have hcard : Fintype.card F2 = 2 := by
    show Fintype.card (ZMod 2) = 2
    simp
  rw [card_linearIndependent hle, hdimDual, hcard]
  -- reindex the product `∏ i : Fin d'` to `∏ i : Fin d` along `d' = d`
  exact Finset.prod_equiv (Fin.castOrderIso hd').toEquiv
    (by simp) (by intro i _; simp)

end SpanCount

/-! ## Real-arithmetic conversion from the integer count to the half-power product -/

section SpanArith

/-- Per-factor identity: for `i ≤ k`, `1 - (1/2)^(k-i) = (2^k - 2^i)/2^k`. -/
theorem one_sub_half_pow_eq_div {i k : ℕ} (h : i ≤ k) :
    (1 : ℝ) - (1 / 2) ^ (k - i) = (2 ^ k - 2 ^ i) / 2 ^ k := by
  have hpow : (2 : ℝ) ^ i * 2 ^ (k - i) = 2 ^ k := by
    rw [← pow_add]
    congr 1
    omega
  have h2 : ((1 : ℝ) / 2) ^ (k - i) = 2 ^ i / 2 ^ k := by
    rw [div_pow, one_pow, ← hpow]
    field_simp
  rw [h2]
  field_simp

/-- The half-power product, rewritten as a single quotient with denominator `(2^d)^k`. -/
theorem prod_one_sub_half_pow_eq_div {d k : ℕ} (hdk : d ≤ k) :
    (∏ i ∈ Finset.range d, (1 - ((1 : ℝ) / 2) ^ (k - i))) =
      (∏ i ∈ Finset.range d, ((2 : ℝ) ^ k - 2 ^ i)) / (2 ^ d) ^ k := by
  have hfac : (∏ i ∈ Finset.range d, (1 - ((1 : ℝ) / 2) ^ (k - i))) =
      ∏ i ∈ Finset.range d, ((2 ^ k - 2 ^ i) / 2 ^ k) := by
    refine Finset.prod_congr rfl (fun i hi => ?_)
    rw [Finset.mem_range] at hi
    exact one_sub_half_pow_eq_div (by omega)
  rw [hfac, Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
  congr 1
  rw [← pow_mul, ← pow_mul, Nat.mul_comm]

/-- Cast the integer spanning-count product into `ℝ` factorwise (each `2^i ≤ 2^k`). -/
theorem cast_prod_sub {d k : ℕ} (hdk : d ≤ k) :
    ((∏ i : Fin d, (2 ^ k - 2 ^ (i : ℕ)) : ℕ) : ℝ) =
      ∏ i ∈ Finset.range d, ((2 : ℝ) ^ k - 2 ^ i) := by
  rw [Fin.prod_univ_eq_prod_range (fun i => 2 ^ k - 2 ^ i) d, Nat.cast_prod]
  refine Finset.prod_congr rfl (fun i hi => ?_)
  rw [Finset.mem_range] at hi
  rw [Nat.cast_sub (Nat.pow_le_pow_right (by norm_num) (by omega))]
  push_cast
  ring

end SpanArith

/--
Exact count of the spanning fraction over `F₂` (the classical surjective-tuple count).

For a finite `F₂`-space `Q` of dimension `d = finrank F₂ Q` and `d ≤ k`, the fraction of `k`-tuples
spanning `Q` equals the standard product `∏_{i<d}(1 - (1/2)^{k-i})`.
-/
theorem spanFraction_eq_prod
    (Q : Type*) [AddCommGroup Q] [Module F2 Q] [Fintype Q] [DecidableEq Q]
    {k : ℕ} (hk : Module.finrank F2 Q ≤ k) :
    spanFraction Q k =
      ∏ i ∈ Finset.range (Module.finrank F2 Q), (1 - ((1 : ℝ) / 2) ^ (k - i)) := by
  classical
  rw [spanFraction, card_spanning_eq_prod hk]
  have hcardQ : (Fintype.card Q : ℝ) = 2 ^ Module.finrank F2 Q := by
    rw [Module.card_eq_pow_finrank (K := F2)]
    have : Fintype.card F2 = 2 := by show Fintype.card (ZMod 2) = 2; simp
    rw [this]
    push_cast
    rfl
  rw [hcardQ, prod_one_sub_half_pow_eq_div hk, cast_prod_sub hk]

/--
The spanning-probability bound: over `F₂`, `k` uniform vectors in a space of dimension `≤ k` span
it with probability at least `1/4`.

This follows from the exact count `spanFraction_eq_prod` and the real-analytic product bound
`prod_one_sub_half_pow_sub_ge_quarter`.
-/
theorem spanFraction_ge_quarter
    (Q : Type*) [AddCommGroup Q] [Module F2 Q] [Fintype Q] [DecidableEq Q]
    {k : ℕ} (hk : Module.finrank F2 Q ≤ k) :
    (1 : ℝ) / 4 ≤ spanFraction Q k := by
  rw [spanFraction_eq_prod Q hk]
  exact prod_one_sub_half_pow_sub_ge_quarter hk


/-! ## Abstract coupon / union-of-independent-cores averaging -/

section CouponUnion

variable {ι Core : Type*} [Fintype ι] [Fintype Core]

omit [Fintype ι] in
/--
Independence factorisation: the expected joint miss-mass of `t` independent uniformly-chosen
cores factors patch-by-patch into a product of the single-core miss-masses.

The sample space is `Fin t → Core` (the `t` cores chosen independently and uniformly), and
`miss c W` is the per-core, per-patch miss weight.  This is `Finset.prod_univ_sum` applied to the
uniform counting measure.
-/
theorem avg_prod_miss_factor
    [Nonempty Core] (t : ℕ) (miss : Core → ι → ℝ) (W : ι) :
    Probability.avg (fun sel : Fin t → Core => ∏ j : Fin t, miss (sel j) W) =
      (Probability.avg (fun c : Core => miss c W)) ^ t := by
  classical
  unfold Probability.avg
  have hcard_pos : 0 < (Fintype.card Core : ℝ) := by
    exact_mod_cast Fintype.card_pos
  rw [show (Finset.univ : Finset (Fin t → Core)) = Fintype.piFinset (fun _ => Finset.univ) by
        ext f; simp]
  rw [← Finset.prod_univ_sum (fun _ : Fin t => (Finset.univ : Finset Core))
        (fun _ : Fin t => fun c : Core => miss c W)]
  rw [Fintype.card_fun, Fintype.card_fin]
  rw [Finset.prod_const, div_pow]
  rw [Finset.card_univ, Fintype.card_fin, Nat.cast_pow]

/--
The minimiser of a finite real-valued function is at most the uniform average of that function.
-/
theorem exists_le_avg
    {α : Type*} [Fintype α] [Nonempty α] (g : α → ℝ) :
    ∃ a : α, g a ≤ Probability.avg g := by
  classical
  obtain ⟨a, _, ha⟩ :=
    Finset.exists_min_image (Finset.univ : Finset α) g
      ⟨Classical.arbitrary α, Finset.mem_univ _⟩
  refine ⟨a, ?_⟩
  have hcard_pos : 0 < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  have hsum : (Fintype.card α : ℝ) * g a ≤ Finset.univ.sum g := by
    have hconst : (∑ _b : α, g a) ≤ Finset.univ.sum g :=
      Finset.sum_le_sum (fun b _ => ha b (Finset.mem_univ b))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hconst
    exact hconst
  unfold Probability.avg
  rw [le_div_iff₀ hcard_pos]
  linarith [hsum]

/--
There exists a choice of `t` cores whose averaged joint miss-mass is at most the average of the
patchwise factorised bound, i.e. at most `avg_W (avg_c miss c W)^t`.
-/
theorem exists_sel_avg_prod_miss_le
    [Nonempty Core] (t : ℕ) (miss : Core → ι → ℝ) :
    ∃ sel : Fin t → Core,
      Probability.avg (fun W : ι => ∏ j : Fin t, miss (sel j) W) ≤
        Probability.avg (fun W : ι => (Probability.avg (fun c : Core => miss c W)) ^ t) := by
  classical
  have : Nonempty (Fin t → Core) := ⟨fun _ => Classical.arbitrary Core⟩
  obtain ⟨sel, hsel⟩ :=
    exists_le_avg
      (fun sel : Fin t → Core => Probability.avg (fun W : ι => ∏ j : Fin t, miss (sel j) W))
  refine ⟨sel, le_trans hsel ?_⟩
  -- swap the two averages and apply the factorisation
  have hswap :
      Probability.avg (fun sel : Fin t → Core =>
          Probability.avg (fun W : ι => ∏ j : Fin t, miss (sel j) W)) =
        Probability.avg (fun W : ι =>
          Probability.avg (fun sel : Fin t → Core => ∏ j : Fin t, miss (sel j) W)) := by
    unfold Probability.avg
    have hcomm :
        (∑ sel : Fin t → Core, ∑ W : ι, ∏ j : Fin t, miss (sel j) W) =
          ∑ W : ι, ∑ sel : Fin t → Core, ∏ j : Fin t, miss (sel j) W :=
      Finset.sum_comm
    have hL :
        (∑ sel : Fin t → Core,
            (∑ W : ι, ∏ j : Fin t, miss (sel j) W) / (Fintype.card ι : ℝ)) /
            (Fintype.card (Fin t → Core) : ℝ) =
          (∑ sel : Fin t → Core, ∑ W : ι, ∏ j : Fin t, miss (sel j) W) /
            ((Fintype.card ι : ℝ) * (Fintype.card (Fin t → Core) : ℝ)) := by
      rw [← Finset.sum_div]; ring
    have hR :
        (∑ W : ι,
            (∑ sel : Fin t → Core, ∏ j : Fin t, miss (sel j) W) /
              (Fintype.card (Fin t → Core) : ℝ)) / (Fintype.card ι : ℝ) =
          (∑ W : ι, ∑ sel : Fin t → Core, ∏ j : Fin t, miss (sel j) W) /
            ((Fintype.card ι : ℝ) * (Fintype.card (Fin t → Core) : ℝ)) := by
      rw [← Finset.sum_div]; ring
    rw [hL, hR, hcomm]
  rw [hswap]
  refine le_of_eq ?_
  refine Probability.avg_eq_of_const (fun W => ?_)
  exact avg_prod_miss_factor t miss W

/--
Cover form of the coupon-union bound.

Let `covers c W` mean "core `c` covers patch `W`".  If for every patch `W` the fraction of cores
covering it is at least `1/4` (equivalently the miss-fraction is at most `3/4`), then there is a
selection of `t` cores such that the fraction of patches not covered by *any* of the `t` cores is
at most `(3/4)^t`.
-/
theorem exists_cover_sel
    [Nonempty Core]
    (covers : Core → ι → Prop) [∀ c W, Decidable (covers c W)]
    (t : ℕ)
    (hcov : ∀ W : ι,
      (1 : ℝ) / 4 ≤ Probability.avg (fun c : Core => if covers c W then (1 : ℝ) else 0)) :
    ∃ sel : Fin t → Core,
      Probability.avg (fun W : ι =>
        if (∀ j : Fin t, ¬ covers (sel j) W) then (1 : ℝ) else 0) ≤ ((3 : ℝ) / 4) ^ t := by
  classical
  -- miss weight per core/patch
  let miss : Core → ι → ℝ := fun c W => if covers c W then (0 : ℝ) else 1
  -- per-patch single-core miss-fraction ≤ 3/4
  have hmiss_le : ∀ W : ι, Probability.avg (fun c : Core => miss c W) ≤ (3 : ℝ) / 4 := by
    intro W
    have hsum :
        Probability.avg (fun c : Core => miss c W) +
            Probability.avg (fun c : Core => if covers c W then (1 : ℝ) else 0) = 1 := by
      rw [← Probability.avg_add]
      have : (fun c : Core => miss c W + (if covers c W then (1 : ℝ) else 0)) =
          fun _ : Core => (1 : ℝ) := by
        funext c; by_cases hc : covers c W <;> simp [miss, hc]
      rw [this]
      simpa using (avg_const (α := Core) (1 : ℝ))
    have := hcov W
    linarith
  -- product of single-core misses is the union-miss indicator
  have hprod_eq : ∀ (sel : Fin t → Core) (W : ι),
      (∏ j : Fin t, miss (sel j) W) =
        (if (∀ j : Fin t, ¬ covers (sel j) W) then (1 : ℝ) else 0) := by
    intro sel W
    by_cases hall : ∀ j : Fin t, ¬ covers (sel j) W
    · rw [ite_eq_left hall]
      refine Finset.prod_eq_one (fun j _ => ?_)
      simp [miss, hall j]
    · rw [ite_eq_right hall]
      simp only [not_forall, not_not] at hall
      obtain ⟨j, hj⟩ := hall
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      simp [miss, hj]
  -- apply the abstract bound
  obtain ⟨sel, hsel⟩ := exists_sel_avg_prod_miss_le t miss
  refine ⟨sel, ?_⟩
  have hrw : (fun W : ι => if (∀ j : Fin t, ¬ covers (sel j) W) then (1 : ℝ) else 0) =
      fun W : ι => ∏ j : Fin t, miss (sel j) W := by
    funext W; exact (hprod_eq sel W).symm
  rw [hrw]
  refine le_trans hsel ?_
  -- the patchwise factor (avg_c miss c W)^t is ≤ (3/4)^t
  have hpt : ∀ W : ι,
      (Probability.avg (fun c : Core => miss c W)) ^ t ≤ ((3 : ℝ) / 4) ^ t := by
    intro W
    have hnonneg : 0 ≤ Probability.avg (fun c : Core => miss c W) := by
      by_cases hCore : Nonempty Core
      · exact Probability.avg_nonneg (fun c => by simp only [miss]; positivity)
      · have : IsEmpty Core := not_nonempty_iff.mp hCore
        simp [Probability.avg]
    exact pow_le_pow_left₀ hnonneg (hmiss_le W) t
  by_cases hι : Nonempty ι
  · calc
      Probability.avg (fun W : ι => (Probability.avg (fun c : Core => miss c W)) ^ t)
          ≤ Probability.avg (fun _W : ι => ((3 : ℝ) / 4) ^ t) := Probability.avg_le_avg hpt
      _ = ((3 : ℝ) / 4) ^ t := avg_const _
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    have : Probability.avg (fun W : ι => (Probability.avg (fun c : Core => miss c W)) ^ t) = 0 := by
      simp [Probability.avg]
    rw [this]
    positivity

end CouponUnion

/-! ## Projection-core compression: the deterministic small global list -/

section Compression

variable {ι Core Label : Type*} [Fintype ι] [Fintype Core] [DecidableEq Label]

/--
Projection-core compression, abstract form.

Inputs:

* a finite family of patches `ι` and a finite family of candidate cores `Core`;
* each core `c` contributes a candidate label set `coreLabels c` of size `≤ M`;
* a *monotone* cover predicate `coversByList Γ W` (covering more labels never destroys cover):
  `Γ₁ ⊆ Γ₂ → coversByList Γ₁ W → coversByList Γ₂ W`;
* for every patch `W`, at least a `1/4` fraction of cores cover it (in the `F₂` setting this is
  `spanFraction_ge_quarter`).

Then for every `η > 0` there is a label set `Λ` (the union of the label sets of
`t = ⌈1/η⌉ + 1` cores) with `|Λ| ≤ M·t` whose non-cover mass is at most `η`.
-/
theorem projectionCore_exists_cover
    [Nonempty Core] [Nonempty ι]
    (coreLabels : Core → Finset Label) (M : ℕ)
    (hcard : ∀ c, (coreLabels c).card ≤ M)
    (coversByList : Finset Label → ι → Prop) [∀ Γ W, Decidable (coversByList Γ W)]
    (hmono : ∀ {Γ₁ Γ₂ : Finset Label}, Γ₁ ⊆ Γ₂ → ∀ W, coversByList Γ₁ W → coversByList Γ₂ W)
    (hcov : ∀ W : ι,
      (1 : ℝ) / 4 ≤
        Probability.avg (fun c : Core => if coversByList (coreLabels c) W then (1 : ℝ) else 0))
    {η : ℝ} (hη0 : 0 < η) :
    ∃ Λ : Finset Label,
      Λ.card ≤ M * (Nat.ceil (1 / η) + 1) ∧
      Probability.avg (fun W : ι => if ¬ coversByList Λ W then (1 : ℝ) else 0) ≤ η := by
  classical
  set t : ℕ := Nat.ceil (1 / η) + 1 with ht
  -- get a good selection of `t` cores
  obtain ⟨sel, hsel⟩ :=
    exists_cover_sel (ι := ι) (Core := Core)
      (fun c W => coversByList (coreLabels c) W) t hcov
  refine ⟨(Finset.univ : Finset (Fin t)).biUnion (fun j => coreLabels (sel j)), ?_, ?_⟩
  · -- size bound: union of `t` sets each of size `≤ M`
    refine le_trans (Finset.card_biUnion_le) ?_
    calc
      (∑ j : Fin t, (coreLabels (sel j)).card)
          ≤ ∑ _j : Fin t, M := Finset.sum_le_sum (fun j _ => hcard (sel j))
      _ = t * M := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ = M * t := by ring
  · -- non-cover mass bound
    set Λ : Finset Label := (Finset.univ : Finset (Fin t)).biUnion (fun j => coreLabels (sel j))
      with hΛ
    -- if Λ does not cover W, then no selected core covers W
    have hsubset_pred : ∀ W : ι,
        (¬ coversByList Λ W) → (∀ j : Fin t, ¬ coversByList (coreLabels (sel j)) W) := by
      intro W hΛW j hjW
      apply hΛW
      have hsub : coreLabels (sel j) ⊆ Λ := by
        rw [hΛ]
        exact Finset.subset_biUnion_of_mem (fun j => coreLabels (sel j)) (Finset.mem_univ j)
      exact hmono hsub W hjW
    -- hence the non-cover indicator is dominated by the "no core covers" indicator
    have hdom :
        Probability.avg (fun W : ι => if ¬ coversByList Λ W then (1 : ℝ) else 0) ≤
          Probability.avg (fun W : ι =>
            if (∀ j : Fin t, ¬ coversByList (coreLabels (sel j)) W) then (1 : ℝ) else 0) := by
      apply Probability.avg_le_avg
      intro W
      by_cases hW : ¬ coversByList Λ W
      · rw [ite_eq_left hW, ite_eq_left (hsubset_pred W hW)]
      · rw [ite_eq_right hW]
        positivity
    -- chain with the coupon bound and `(3/4)^t ≤ η`
    refine le_trans hdom (le_trans hsel ?_)
    by_cases hη1 : η ≤ 1
    · exact AffineProjectionQuotientEdge.three_fourths_pow_ceil_inv_add_one_le hη0 hη1
    · -- η > 1: even the crude bound `(3/4)^t ≤ 1 < η` works
      have hη1' : (1 : ℝ) < η := lt_of_not_ge hη1
      have h34 : ((3 : ℝ) / 4) ^ t ≤ 1 := by
        apply pow_le_one₀ <;> norm_num
      linarith [hη1']

end Compression

end

end ProjectionCore

end
end UniqueGames
