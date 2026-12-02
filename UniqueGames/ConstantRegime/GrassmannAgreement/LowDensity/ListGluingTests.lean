import Boolean.FiniteGroup.Basic
import UniqueGames.ConstantRegime.GrassmannAgreement.LowDensity.ListGluingFrontier
import UniqueGames.ConstantRegime.GrassmannAgreement.LowDensity.FinitePrimitives
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Low-density list-gluing guardrail examples

These finite examples record small obstructions from the low-density notes.  They are not part of
the final reduction; they prevent later interfaces from silently asserting false strengthening of
cover-style local agreement.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace GrassmannAgreement
open Boolean

/--
One hyperplane witness does not identify a whole patch functional.

In the one-dimensional `F₂`-space, the zero functional and the identity functional agree on the
zero hyperplane but are distinct globally.
-/
theorem exists_distinct_functionals_equal_on_one_hyperplane :
    ∃ a a' : F2 →ₗ[F2] F2,
      a ≠ a' ∧
        ∃ H : Submodule F2 F2,
          H < ⊤ ∧
            Module.finrank F2 H = 0 ∧
              ∀ x : F2, x ∈ H → a x = a' x := by
  classical
  refine ⟨0, LinearMap.id, ?_, ⊥, ?_, ?_, ?_⟩
  · intro h
    have hfun := congrArg (fun f : F2 →ₗ[F2] F2 => f 1) h
    simp at hfun
  · have hne : (⊥ : Submodule F2 F2) ≠ ⊤ := by
      intro htop
      have hmem : (1 : F2) ∈ (⊥ : Submodule F2 F2) := by
        rw [htop]
        simp
      simp at hmem
    exact lt_of_le_of_ne bot_le hne
  · rw [finrank_bot]
  · intro x hx
    have hxzero : x = 0 := by
      simpa using hx
    simp [hxzero]

/-- The three-edge odd-cycle relation: two equality edges and one inequality edge. -/
def oddCycleRel (e : Fin 3) (x y : Bool) : Prop :=
  if e = (2 : Fin 3) then x ≠ y else x = y

/-- Every left endpoint label has a compatible right endpoint label on every odd-cycle edge. -/
theorem oddCycle_exactCover_left (e : Fin 3) (x : Bool) :
    ∃ y : Bool, oddCycleRel e x y := by
  classical
  by_cases he : e = (2 : Fin 3)
  · cases x <;> simp [oddCycleRel, he]
  · exact ⟨x, by simp [oddCycleRel, he]⟩

/-- Every right endpoint label has a compatible left endpoint label on every odd-cycle edge. -/
theorem oddCycle_exactCover_right (e : Fin 3) (y : Bool) :
    ∃ x : Bool, oddCycleRel e x y := by
  classical
  by_cases he : e = (2 : Fin 3)
  · cases y <;> simp [oddCycleRel, he]
  · exact ⟨y, by simp [oddCycleRel, he]⟩

/--
Exact edgewise two-sided cover compatibility does not imply a globally consistent selector.

The first two edges force equality around a three-cycle, while the last edge requires inequality.
-/
theorem oddCycle_exactCover_no_globalSelector :
    ¬ ∃ x : Fin 3 → Bool,
      oddCycleRel (0 : Fin 3) (x 0) (x 1) ∧
      oddCycleRel (1 : Fin 3) (x 1) (x 2) ∧
      oddCycleRel (2 : Fin 3) (x 2) (x 0) := by
  classical
  rintro ⟨x, h01, h12, h20⟩
  simp [oddCycleRel] at h01 h12 h20
  have hx20 : x 2 = x 0 := h12.symm.trans h01.symm
  exact h20 hx20

/--
For a one-edge bounded-list instance with a single compatible pair, uniform independent
selection succeeds with probability exactly `1 / M^2`.
-/
theorem selector_div_sq_bound_is_tight (M : ℕ) [NeZero M] :
    Probability.avg (fun p : Fin M × Fin M =>
      if p.1 = (0 : Fin M) ∧ p.2 = (0 : Fin M) then (1 : ℝ) else 0) =
        1 / ((M : ℝ) ^ 2) := by
  classical
  have hsum :
      (∑ p : Fin M × Fin M,
        if p.1 = (0 : Fin M) ∧ p.2 = (0 : Fin M) then (1 : ℝ) else 0) = 1 := by
    rw [Finset.sum_eq_single_of_mem ((0 : Fin M), (0 : Fin M)) (Finset.mem_univ _)]
    · simp
    · intro p _ hp
      by_cases hpair : p.1 = (0 : Fin M) ∧ p.2 = (0 : Fin M)
      · have hp_eq : p = ((0 : Fin M), (0 : Fin M)) := by
          ext <;> simp [hpair.1, hpair.2]
        exact (hp hp_eq).elim
      · simp [hpair]
  unfold Probability.avg
  rw [hsum]
  simp [Fintype.card_prod, Fintype.card_fin, pow_two]

/-- Weighted mass of a finite predicate. -/
def finiteWeightedPredicateMass {α : Type*} [Fintype α]
    (w : α → ℝ) (P : α → Prop) [DecidablePred P] : ℝ :=
  ∑ a : α, w a * if P a then (1 : ℝ) else 0

/-- The weight concentrated on the zero patch of `Fin n`. -/
def concentratedZeroFinWeight (n : ℕ) [NeZero n] (i : Fin n) : ℝ :=
  if i = (0 : Fin n) then 1 else 0

/-- The singleton explained patch predicate on `Fin n`. -/
def zeroFinPatchExplained (n : ℕ) [NeZero n] (i : Fin n) : Prop :=
  i = (0 : Fin n)

instance instDecidablePredZeroFinPatchExplained (n : ℕ) [NeZero n] :
    DecidablePred (zeroFinPatchExplained n) := by
  intro i
  unfold zeroFinPatchExplained
  infer_instance

/--
Weighted explanation alone does not imply uniform patch explanation.

On `n` patches, if the occurrence weight is concentrated on one explained patch, weighted
explained mass is `1` while the uniform explained patch mass is only `1 / n`.
-/
theorem weightedExplanation_not_uniform_without_domination (n : ℕ) [NeZero n] :
    finiteWeightedPredicateMass
        (concentratedZeroFinWeight n) (zeroFinPatchExplained n) = 1 ∧
      Probability.avg (fun i : Fin n =>
        if zeroFinPatchExplained n i then (1 : ℝ) else 0) = 1 / (n : ℝ) := by
  classical
  have hzero_sum :
      (∑ i : Fin n, if i = (0 : Fin n) then (1 : ℝ) else 0) = 1 := by
    rw [Finset.sum_eq_single_of_mem (0 : Fin n) (Finset.mem_univ _)]
    · simp
    · intro i _ hi
      simp [hi]
  constructor
  · unfold finiteWeightedPredicateMass concentratedZeroFinWeight zeroFinPatchExplained
    calc
      (∑ i : Fin n,
          (if i = (0 : Fin n) then (1 : ℝ) else 0) *
            if i = (0 : Fin n) then (1 : ℝ) else 0)
          = ∑ i : Fin n, if i = (0 : Fin n) then (1 : ℝ) else 0 := by
            apply Finset.sum_congr rfl
            intro i _
            by_cases hi : i = (0 : Fin n) <;> simp [hi]
      _ = 1 := hzero_sum
  · have htarget_sum :
        (∑ i : Fin n, if zeroFinPatchExplained n i then (1 : ℝ) else 0) = 1 := by
      unfold zeroFinPatchExplained
      exact hzero_sum
    unfold Probability.avg
    rw [htarget_sum]
    simp [Fintype.card_fin]

/--
The generic dense-explainer list size lower bound is incompatible with the binary collision
budget.  This is the quantitative core of the obstruction: once `L ≥ 2^(r+1)`, the sufficient
condition `32 L^2 ≤ 2^r` is impossible.
-/
theorem denseExplainerGreedy_bound_violates_binaryCollisionBudget
    (r L : ℕ) (hL : 2 ^ (r + 1) ≤ L) :
    (2 : ℝ) ^ r < 32 * (L : ℝ) ^ 2 := by
  have hL_real : (2 : ℝ) ^ (r + 1) ≤ (L : ℝ) := by
    exact_mod_cast hL
  have hpow_lower : (1 : ℝ) ≤ (2 : ℝ) ^ r := by
    exact one_le_pow₀ (a := (2 : ℝ)) (by norm_num)
  have htarget : (2 : ℝ) ^ r < 32 * ((2 : ℝ) ^ (r + 1)) ^ 2 := by
    have hsucc : (2 : ℝ) ^ (r + 1) = 2 * (2 : ℝ) ^ r := by
      rw [pow_succ]
      ring
    rw [hsucc]
    nlinarith
  have hsq :
      32 * ((2 : ℝ) ^ (r + 1)) ^ 2 ≤ 32 * (L : ℝ) ^ 2 := by
    have hleft_nonneg : 0 ≤ (2 : ℝ) ^ (r + 1) := by
      positivity
    have hL_nonneg : 0 ≤ (L : ℝ) := by
      positivity
    have hsq_base : ((2 : ℝ) ^ (r + 1)) ^ 2 ≤ (L : ℝ) ^ 2 := by
      nlinarith
    nlinarith
  exact htarget.trans_le hsq

end GrassmannAgreement

end

end UniqueGames.ConstantRegime
