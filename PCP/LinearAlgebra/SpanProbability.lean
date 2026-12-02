import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Probability.Events.ProductConditioning

/-!
# Finite span probabilities

This file proves elementary finite vector-space probability estimates: a random
ambient vector lands in a low-dimensional submodule with probability bounded by
the corresponding cardinality ratio, and the usual one- and two-vector span
degeneracy events have the expected finite-field losses.
-/

namespace PCP
namespace ReedMuller
open Probability

open scoped BigOperators

noncomputable section

section SubmoduleProbability

variable {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Fintype V]

omit [Fintype K] in
/--
Uniform probability that a random vector lands in a finite submodule is the
submodule cardinality divided by the ambient cardinality.
-/
theorem eventProb_mem_submodule_eq_card_div (W : Submodule K V) [Fintype W] :
    eventProb (fun x : V => x ∈ W) =
      (Fintype.card W : ℝ) / (Fintype.card V : ℝ) := by
  classical
  change Probability.avg (fun x : V => if x ∈ W then (1 : ℝ) else 0) =
    (Fintype.card W : ℝ) / (Fintype.card V : ℝ)
  rw [Probability.avg_dite_indicator]
  rw [← Fintype.card_subtype]

/--
A finite submodule of dimension at most `r` catches a uniformly random ambient
vector with probability at most `|K|^r / |V|`.
-/
theorem eventProb_mem_submodule_le_pow_finrank_div (W : Submodule K V) {r : ℕ}
    (hr : Module.finrank K W ≤ r) :
    eventProb (fun x : V => x ∈ W) ≤
      (Fintype.card K : ℝ) ^ r / (Fintype.card V : ℝ) := by
  classical
  let : Fintype W := Fintype.ofFinite W
  rw [eventProb_mem_submodule_eq_card_div]
  have hWcard_nat : Fintype.card W = Fintype.card K ^ Module.finrank K W :=
    Module.card_eq_pow_finrank (K := K) (V := W)
  have hWcard : (Fintype.card W : ℝ) = (Fintype.card K : ℝ) ^ Module.finrank K W := by
    exact_mod_cast hWcard_nat
  rw [hWcard]
  apply div_le_div_of_nonneg_right
  · exact pow_le_pow_right₀ (by exact_mod_cast (Fintype.one_lt_card (α := K)).le) hr
  · exact Nat.cast_nonneg _

end SubmoduleProbability

section CoordinateSpan

variable {K : Type*} [Field K] [Fintype K]

/--
For a fixed direction `u`, the probability that a random vector in `K^m` lies
on the line spanned by `u` is at most `|K| / |K|^m`.
-/
theorem eventProb_mem_span_singleton_le (m : ℕ) (u : Fin m → K) :
    eventProb (fun z : Fin m → K => z ∈ (K ∙ u)) ≤
      (Fintype.card K : ℝ) / (Fintype.card K : ℝ) ^ m := by
  classical
  let W : Submodule K (Fin m → K) := K ∙ u
  have hfinrank : Module.finrank K W ≤ 1 := by
    let s : Set (Fin m → K) := {u}
    have hs : s.Finite := Set.finite_singleton u
    let : Fintype s := hs.fintype
    rw [show W = Submodule.span K s by rfl]
    calc
      Module.finrank K ↥(Submodule.span K s) ≤ s.toFinset.card := finrank_span_le_card s
      _ ≤ 1 := by simp [s]
  have h := eventProb_mem_submodule_le_pow_finrank_div (K := K)
    (V := Fin m → K) W hfinrank
  have hcardV_nat : Fintype.card (Fin m → K) = Fintype.card K ^ m := by
    rw [Fintype.card_fun, Fintype.card_fin]
  have hcardV : (Fintype.card (Fin m → K) : ℝ) = (Fintype.card K : ℝ) ^ m := by
    exact_mod_cast hcardV_nat
  rw [hcardV] at h
  simp [W] at h
  exact h

/--
For fixed vectors `u v`, the probability that a random vector in `K^m` lies in
the span of `{u,v}` is at most `|K|^2 / |K|^m`.
-/
theorem eventProb_mem_span_pair_le (m : ℕ) (u v : Fin m → K) :
    eventProb (fun z : Fin m → K =>
        z ∈ Submodule.span K ({u, v} : Set (Fin m → K))) ≤
      (Fintype.card K : ℝ) ^ (2 : ℕ) / (Fintype.card K : ℝ) ^ m := by
  classical
  let s : Set (Fin m → K) := {u, v}
  have hs : s.Finite := (Set.finite_singleton v).insert u
  let : Fintype s := hs.fintype
  let W : Submodule K (Fin m → K) := Submodule.span K s
  have hs_card : s.toFinset.card ≤ 2 := by
    by_cases h : u = v
    · subst v
      simp [s]
    · have hn : s.ncard = 2 := by
        dsimp [s]
        exact Set.ncard_pair h
      have hto := Set.ncard_eq_toFinset_card s hs
      have hcard_to : hs.toFinset.card = Fintype.card s := hs.card_toFinset
      have hcard_sub : Fintype.card s = 2 := by
        rw [← hcard_to]
        rw [← hto]
        exact hn
      rw [Set.toFinset_card]
      omega
  have hfinrank : Module.finrank K W ≤ 2 :=
    (finrank_span_le_card s).trans hs_card
  have h := eventProb_mem_submodule_le_pow_finrank_div (K := K)
    (V := Fin m → K) W hfinrank
  have hcardV_nat : Fintype.card (Fin m → K) = Fintype.card K ^ m := by
    rw [Fintype.card_fun, Fintype.card_fin]
  have hcardV : (Fintype.card (Fin m → K) : ℝ) = (Fintype.card K : ℝ) ^ m := by
    exact_mod_cast hcardV_nat
  rw [hcardV] at h
  simp [W, s] at h
  exact h

/--
For two independent random directions, the probability that the second lies
in the line spanned by the first is at most `|K| / |K|^m`.
-/
theorem eventProb_pair_second_mem_span_first_le (m : ℕ) :
    eventProb (fun yy : (Fin m → K) × (Fin m → K) => yy.2 ∈ (K ∙ yy.1)) ≤
      (Fintype.card K : ℝ) / (Fintype.card K : ℝ) ^ m := by
  classical
  exact eventProb_prod_le_of_right_fiber_bound
    (A := Fin m → K) (B := Fin m → K)
    (E := fun yy : (Fin m → K) × (Fin m → K) => yy.2 ∈ (K ∙ yy.1))
    (fun y => eventProb_mem_span_singleton_le (K := K) m y)

/--
For two independent uniform vectors `y₁, y₂ ∈ K^m`, the probability that `y₁ = 0` or
`y₂ ∈ K ∙ y₁` (the pair is linearly dependent) is at most `1 / |K|^m + |K| / |K|^m`.
-/
theorem eventProb_pair_first_zero_or_second_mem_span_first_le
    [DecidableEq K] (m : ℕ) :
    eventProb (fun yy : (Fin m → K) × (Fin m → K) =>
        yy.1 = 0 ∨ yy.2 ∈ (K ∙ yy.1)) ≤
      1 / (Fintype.card K : ℝ) ^ m +
        (Fintype.card K : ℝ) / (Fintype.card K : ℝ) ^ m := by
  classical
  have hor := eventProb_or_le
    (Ω := (Fin m → K) × (Fin m → K))
    (A := fun yy : (Fin m → K) × (Fin m → K) => yy.1 = 0)
    (B := fun yy : (Fin m → K) × (Fin m → K) => yy.2 ∈ (K ∙ yy.1))
  have hzero_eq : eventProb (fun yy : (Fin m → K) × (Fin m → K) => yy.1 = 0) =
      1 / (Fintype.card K : ℝ) ^ m := by
    have hbase := eventProb_prod_first_eq_zero
      (A := Fin m → K) (B := Fin m → K)
    simpa [one_div, Fintype.card_fun, Fintype.card_fin] using hbase
  have hspan := eventProb_pair_second_mem_span_first_le (K := K) m
  nlinarith

/--
The bound of `eventProb_pair_first_zero_or_second_mem_span_first_le` in the form used in the
Moshkovitz–Raz low-degree test analysis: `1 / |K|^m + |K| / |K|^m ≤ 2 |K| / |K|^m`.
-/
theorem eventProb_pair_first_zero_or_second_mem_span_first_le_two_mul
    [DecidableEq K] (m : ℕ) :
    eventProb (fun yy : (Fin m → K) × (Fin m → K) =>
        yy.1 = 0 ∨ yy.2 ∈ (K ∙ yy.1)) ≤
      2 * (Fintype.card K : ℝ) / (Fintype.card K : ℝ) ^ m := by
  have hraw := eventProb_pair_first_zero_or_second_mem_span_first_le (K := K) m
  have hcard_ge_one : (1 : ℝ) ≤ Fintype.card K := by
    exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos : 0 < Fintype.card K))
  have hden_pos : 0 < (Fintype.card K : ℝ) ^ m := by
    positivity
  have hcompress :
      1 / (Fintype.card K : ℝ) ^ m +
          (Fintype.card K : ℝ) / (Fintype.card K : ℝ) ^ m ≤
        2 * (Fintype.card K : ℝ) / (Fintype.card K : ℝ) ^ m := by
    have hnum : (1 : ℝ) + (Fintype.card K : ℝ) ≤
        2 * (Fintype.card K : ℝ) := by
      nlinarith
    calc
      1 / (Fintype.card K : ℝ) ^ m +
          (Fintype.card K : ℝ) / (Fintype.card K : ℝ) ^ m
          = (1 + (Fintype.card K : ℝ)) / (Fintype.card K : ℝ) ^ m := by
            ring
      _ ≤ (2 * (Fintype.card K : ℝ)) / (Fintype.card K : ℝ) ^ m := by
            exact div_le_div_of_nonneg_right hnum hden_pos.le
      _ = 2 * (Fintype.card K : ℝ) / (Fintype.card K : ℝ) ^ m := by
            ring
  exact hraw.trans hcompress

/--
The same degeneracy bound as `2 / |K|^(m-1)` (using `2 |K| / |K|^m = 2 / |K|^(m-1)` for
`0 < m`).
-/
theorem eventProb_pair_first_zero_or_second_mem_span_first_le_two_div_pred
    [DecidableEq K] {m : ℕ} (hm : 0 < m) :
    eventProb (fun yy : (Fin m → K) × (Fin m → K) =>
        yy.1 = 0 ∨ yy.2 ∈ (K ∙ yy.1)) ≤
      2 / (Fintype.card K : ℝ) ^ (m - 1) := by
  have h := eventProb_pair_first_zero_or_second_mem_span_first_le_two_mul
    (K := K) m
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  have hcard_ne : (Fintype.card K : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card K ≠ 0)
  calc
    eventProb (fun yy : (Fin (m' + 1) → K) × (Fin (m' + 1) → K) =>
        yy.1 = 0 ∨ yy.2 ∈ (K ∙ yy.1))
        ≤ 2 * (Fintype.card K : ℝ) /
            (Fintype.card K : ℝ) ^ (m' + 1) := h
    _ = 2 / (Fintype.card K : ℝ) ^ m' := by
        rw [pow_succ]
        field_simp [hcard_ne]

/--
For independent uniform `z, y₁, y₂ ∈ K^m`, the probability that the directions `y₁, y₂` are
linearly dependent (`y₁ = 0` or `y₂ ∈ K ∙ y₁`) or the base point `z` lies in their span is at
most `(1 / |K|^m + |K| / |K|^m) + |K|² / |K|^m`.
-/
theorem eventProb_triple_direction_degenerate_or_first_mem_span_pair_le
    [DecidableEq K] (m : ℕ) :
    eventProb (fun sample : (Fin m → K) × ((Fin m → K) × (Fin m → K)) =>
        sample.2.1 = 0 ∨ sample.2.2 ∈ (K ∙ sample.2.1) ∨
          sample.1 ∈ Submodule.span K
            ({sample.2.1, sample.2.2} : Set (Fin m → K))) ≤
      (1 / (Fintype.card K : ℝ) ^ m +
          (Fintype.card K : ℝ) / (Fintype.card K : ℝ) ^ m) +
        (Fintype.card K : ℝ) ^ (2 : ℕ) / (Fintype.card K : ℝ) ^ m := by
  classical
  let A : (Fin m → K) × ((Fin m → K) × (Fin m → K)) → Prop :=
    fun sample => sample.2.1 = 0 ∨ sample.2.2 ∈ (K ∙ sample.2.1)
  let B : (Fin m → K) × ((Fin m → K) × (Fin m → K)) → Prop :=
    fun sample => sample.1 ∈ Submodule.span K
      ({sample.2.1, sample.2.2} : Set (Fin m → K))
  have hor := eventProb_or_le
    (Ω := (Fin m → K) × ((Fin m → K) × (Fin m → K))) A B
  have hA : eventProb A ≤
      1 / (Fintype.card K : ℝ) ^ m +
        (Fintype.card K : ℝ) / (Fintype.card K : ℝ) ^ m := by
    apply eventProb_prod_le_of_right_fiber_bound
      (A := Fin m → K) (B := (Fin m → K) × (Fin m → K)) A
    intro z
    simpa [A] using eventProb_pair_first_zero_or_second_mem_span_first_le (K := K) m
  have hB : eventProb B ≤
      (Fintype.card K : ℝ) ^ (2 : ℕ) / (Fintype.card K : ℝ) ^ m := by
    apply eventProb_prod_le_of_left_fiber_bound
      (A := Fin m → K) (B := (Fin m → K) × (Fin m → K)) B
    intro yy
    simpa [B] using eventProb_mem_span_pair_le (K := K) m yy.1 yy.2
  have hmono :
      eventProb (fun sample : (Fin m → K) × ((Fin m → K) × (Fin m → K)) =>
          sample.2.1 = 0 ∨ sample.2.2 ∈ (K ∙ sample.2.1) ∨
            sample.1 ∈ Submodule.span K
              ({sample.2.1, sample.2.2} : Set (Fin m → K))) ≤
        eventProb (fun sample : (Fin m → K) × ((Fin m → K) × (Fin m → K)) =>
          A sample ∨ B sample) := by
    apply eventProb_mono
    intro sample hsample
    simpa [A, B, or_assoc] using hsample
  nlinarith

end CoordinateSpan

end

end ReedMuller
end PCP
