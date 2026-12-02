import Grassmann.Pseudorandom.Zoom.Lemma319.J2Estimate

/-!
# Single-tail `j = 3` estimate

The `j = 3` two-fixed-prefix ambient single-tail estimate of TR18-006 Lemma 3.19 with the
paper's constants and its transport to zoom-level coefficients, together with the general facts
that a positive zoom-level completion sum is supported on independent completions and that
bounded fixed-prefix sub-sums transfer to zero-tail ambient coefficients.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open scoped BigOperators
open Boolean

universe u


/-- The `j = 3` two-fixed-prefix ambient single-tail estimate, with the paper's constant. -/
theorem sum_fourierCoeff_single_tail_fixedPrefix_two_sq_le_j3_paper
    {q n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    {B : Pairing V} (hB : PairingOrthogonal B)
    {A : V} (hA : A ≠ 0) {F : HVertex (Fin ((2 + q) + n)) V → ℝ}
    (hF : BasisInvariant F) {eps : ℝ}
    (hpr : HPseudorandom F ((2 + q) + 1) eps)
    (h01 : ∀ x, F x = 0 ∨ F x = 1) (P : Fin 2 → V)
    (target : Fin n) (hn : 0 < n) :
    (∑ T : fixedPrefixIndependentCompletions (q := q) A P,
        (fourierCoeff B F (Fin.append (Fin.append P T.1) (Pi.single target A))) ^ 2) ≤
      (((2 : ℝ) ^ (4 * ((2 + q) + 1) * ((2 + q) + 1)) * eps) /
        (2 : ℝ) ^ (((2 + q) + 2 + 2) * ((2 + q) + n))) := by
  have heps_nonneg : 0 ≤ eps := by
    have havg_nonneg : 0 ≤ Probability.avg F := by
      apply Probability.avg_nonneg
      intro x
      rcases h01 x with hx | hx <;> simp [hx]
    exact havg_nonneg.trans hpr.avg_le_eps
  exact (sum_fourierCoeff_single_tail_fixedPrefix_two_sq_le_j3_components
    hB hA hF hpr h01 P target hn).trans
      (zoomOutCrudeFactor_fixedPrefix_components_le_paper 2 q n heps_nonneg)

/--
The `j = 3` fixed-prefix estimate for zoom-level coefficients, with the paper's constant,
restricted to independent completions.
-/
theorem sum_fourierCoeff_zoomLevel_three_fixedCharacters_independent_sq_le_j3_paper
    {q n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {A : V} (hA : A ≠ 0) (P : Fin 2 → V)
    {F : HVertex (Fin (((2 + q) + 1) + n)) V → ℝ} (hF : BasisInvariant F)
    {eps : ℝ} (hpr : HPseudorandom F ((2 + q) + 1) eps)
    (h01 : ∀ x, F x = 0 ∨ F x = 1) :
    (∑ T : fixedPrefixIndependentCompletions (q := q) A P,
        (fourierCoeff B (zoomLevel ((2 + q) + 1) n F)
          (Fin.cons A (Fin.append P T.1))) ^ 2) ≤
      (((2 : ℝ) ^ (4 * ((2 + q) + 1) * ((2 + q) + 1)) * eps) /
        (2 : ℝ) ^ (((2 + q) + 2 + 2) * (((2 + q) + 1) + n))) := by
  classical
  let hlen : (2 + q) + (1 + n) = ((2 + q) + 1) + n := by omega
  let F0 : HVertex (Fin ((2 + q) + (1 + n))) V → ℝ := recastTupleFunction hlen F
  let target : Fin (1 + n) := ⟨0, by omega⟩
  have hF0 : BasisInvariant F0 := by
    dsimp [F0]
    exact recastTupleFunction_basisInvariant hlen hF
  have hpr0 : HPseudorandom F0 ((2 + q) + 1) eps := by
    dsimp [F0]
    exact HPseudorandom.recastTupleFunction hlen hpr
  have h010 : ∀ x : HVertex (Fin ((2 + q) + (1 + n))) V, F0 x = 0 ∨ F0 x = 1 := by
    intro x
    dsimp [F0]
    exact h01 (finTupleCast hlen x)
  have hsingle :=
    sum_fourierCoeff_single_tail_fixedPrefix_two_sq_le_j3_paper
      (q := q) (n := 1 + n) hB hA hF0 hpr0 h010 P target (by omega)
  have hcoeff (T : fixedPrefixIndependentCompletions (q := q) A P) :
      fourierCoeff B (zoomLevel ((2 + q) + 1) n F)
          (Fin.cons A (Fin.append P T.1)) =
        fourierCoeff B F0 (Fin.append (Fin.append P T.1) (Pi.single target A)) := by
    have hzoom :
        fourierCoeff B (zoomLevel ((2 + q) + 1) n F)
            (Fin.cons A (Fin.append P T.1)) =
          fourierCoeff B F
            (Fin.append (Fin.cons A (Fin.append P T.1)) (fun _ : Fin n => 0)) :=
      fourierCoeff_zoomLevel_eq_fourierCoeff_append_zero_of_linearIndependent
        B hB hF T.2
    have hrecast :
        fourierCoeff B F0 (Fin.append (Fin.append P T.1) (Pi.single target A)) =
          fourierCoeff B F
            (finTupleCast hlen (Fin.append (Fin.append P T.1) (Pi.single target A))) := by
      dsimp [F0]
      rw [fourierCoeff_recastTupleFunction hlen]
    have hspan :
        Submodule.span F2
            (Set.range
              (Fin.append (Fin.cons A (Fin.append P T.1)) (fun _ : Fin n => 0))) =
          Submodule.span F2
            (Set.range
              (finTupleCast hlen (Fin.append (Fin.append P T.1) (Pi.single target A)))) := by
      calc
        Submodule.span F2
            (Set.range
              (Fin.append (Fin.cons A (Fin.append P T.1)) (fun _ : Fin n => 0)))
            = Submodule.span F2 (Set.range (Fin.cons A (Fin.append P T.1))) := by
              rw [span_range_append_zero_frequency]
        _ = Submodule.span F2
              (Set.range (Fin.append (Fin.append P T.1) (Pi.single target A))) := by
              rw [span_range_append_single_tail_frequency A (Fin.append P T.1) target]
        _ = Submodule.span F2
              (Set.range
                (finTupleCast hlen (Fin.append (Fin.append P T.1) (Pi.single target A)))) := by
              rw [span_range_finTupleCast hlen]
    have hsame :
        fourierCoeff B F
            (Fin.append (Fin.cons A (Fin.append P T.1)) (fun _ : Fin n => 0)) =
          fourierCoeff B F
            (finTupleCast hlen (Fin.append (Fin.append P T.1) (Pi.single target A))) :=
      fourierCoeff_eq_of_span_eq B hF hspan
    calc
      fourierCoeff B (zoomLevel ((2 + q) + 1) n F)
          (Fin.cons A (Fin.append P T.1))
          = fourierCoeff B F
              (Fin.append (Fin.cons A (Fin.append P T.1)) (fun _ : Fin n => 0)) := hzoom
      _ = fourierCoeff B F
            (finTupleCast hlen (Fin.append (Fin.append P T.1) (Pi.single target A))) := hsame
      _ = fourierCoeff B F0 (Fin.append (Fin.append P T.1) (Pi.single target A)) :=
            hrecast.symm
  have hsum_eq :
      (∑ T : fixedPrefixIndependentCompletions (q := q) A P,
          (fourierCoeff B (zoomLevel ((2 + q) + 1) n F)
            (Fin.cons A (Fin.append P T.1))) ^ 2) =
        ∑ T : fixedPrefixIndependentCompletions (q := q) A P,
          (fourierCoeff B F0 (Fin.append (Fin.append P T.1) (Pi.single target A))) ^ 2 := by
    apply Finset.sum_congr rfl
    intro T _
    rw [hcoeff T]
  rw [hsum_eq]
  calc
    (∑ T : fixedPrefixIndependentCompletions (q := q) A P,
        (fourierCoeff B F0 (Fin.append (Fin.append P T.1) (Pi.single target A))) ^ 2)
        ≤ (((2 : ℝ) ^ (4 * ((2 + q) + 1) * ((2 + q) + 1)) * eps) /
            (2 : ℝ) ^ (((2 + q) + 2 + 2) * ((2 + q) + (1 + n)))) := hsingle
    _ = (((2 : ℝ) ^ (4 * ((2 + q) + 1) * ((2 + q) + 1)) * eps) /
        (2 : ℝ) ^ (((2 + q) + 2 + 2) * (((2 + q) + 1) + n))) := by
          rw [show (2 + q) + (1 + n) = ((2 + q) + 1) + n by omega]

/--
After fixing three leading characters, the unrestricted completion sum for the
`j = 3` zoom-level estimate is exactly the sum over independent completions.
-/
theorem sum_fourierCoeff_zoomLevel_three_fixedCharacters_sq_eq_independent_sum
    {q n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) {A : V} (P : Fin 2 → V)
    {F : HVertex (Fin (((2 + q) + 1) + n)) V → ℝ} (hF : BasisInvariant F) :
    (∑ T : Fin q → V,
        (fourierCoeff B (zoomLevel ((2 + q) + 1) n F)
          (Fin.cons A (Fin.append P T))) ^ 2) =
      ∑ T : fixedPrefixIndependentCompletions (q := q) A P,
        (fourierCoeff B (zoomLevel ((2 + q) + 1) n F)
          (Fin.cons A (Fin.append P T.1))) ^ 2 := by
  classical
  let pred : (Fin q → V) → Prop := fun T =>
    LinearIndependent F2 (Fin.cons A (Fin.append P T))
  calc
    (∑ T : Fin q → V,
        (fourierCoeff B (zoomLevel ((2 + q) + 1) n F)
          (Fin.cons A (Fin.append P T))) ^ 2)
        = ∑ T : Fin q → V,
            if pred T then
              (fourierCoeff B (zoomLevel ((2 + q) + 1) n F)
                (Fin.cons A (Fin.append P T))) ^ 2
            else 0 := by
          apply Finset.sum_congr rfl
          intro T _
          by_cases hT : pred T
          · simp [hT]
          · rw [ite_eq_right hT]
            rw [fourierCoeff_zoomLevel_succ_eq_zero_of_not_linearIndependent B hF hT]
            simp
    _ = ∑ T : {T : Fin q → V // pred T},
        (fourierCoeff B (zoomLevel ((2 + q) + 1) n F)
          (Fin.cons A (Fin.append P T.1))) ^ 2 := by
          rw [← Finset.sum_filter]
          rw [← Finset.sum_subtype_eq_sum_filter]
          have hfinset :
              Finset.subtype pred (Finset.univ : Finset (Fin q → V)) =
                (Finset.univ : Finset {T : Fin q → V // pred T}) := by
            ext T
            simp [pred]
          rw [hfinset]

/-- The `j = 3` fixed-prefix zoom-level estimate, with the paper's constant, in unrestricted
form. -/
theorem sum_fourierCoeff_zoomLevel_three_fixedCharacters_sq_le_j3_paper
    {q n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (A : V) (P : Fin 2 → V)
    {F : HVertex (Fin (((2 + q) + 1) + n)) V → ℝ} (hF : BasisInvariant F)
    {eps : ℝ} (hpr : HPseudorandom F ((2 + q) + 1) eps)
    (h01 : ∀ x, F x = 0 ∨ F x = 1) :
    (∑ T : Fin q → V,
        (fourierCoeff B (zoomLevel ((2 + q) + 1) n F)
          (Fin.cons A (Fin.append P T))) ^ 2) ≤
      (((2 : ℝ) ^ (4 * ((2 + q) + 1) * ((2 + q) + 1)) * eps) /
        (2 : ℝ) ^ (((2 + q) + 2 + 2) * (((2 + q) + 1) + n))) := by
  classical
  have heps_nonneg : 0 ≤ eps := by
    have havg_nonneg : 0 ≤ Probability.avg F := by
      apply Probability.avg_nonneg
      intro x
      rcases h01 x with hx | hx <;> simp [hx]
    exact havg_nonneg.trans hpr.avg_le_eps
  have hrhs_nonneg :
      0 ≤ (((2 : ℝ) ^ (4 * ((2 + q) + 1) * ((2 + q) + 1)) * eps) /
        (2 : ℝ) ^ (((2 + q) + 2 + 2) * (((2 + q) + 1) + n))) := by
    exact div_nonneg (mul_nonneg (by positivity) heps_nonneg) (by positivity)
  by_cases hA : A = 0
  · have hsum_zero :
        (∑ T : Fin q → V,
            (fourierCoeff B (zoomLevel ((2 + q) + 1) n F)
              (Fin.cons A (Fin.append P T))) ^ 2) = 0 := by
      apply Finset.sum_eq_zero
      intro T _
      have hdep : ¬ LinearIndependent F2 (Fin.cons A (Fin.append P T)) := by
        intro hlin
        have hmem : A ∈ Submodule.span F2 (Set.range (Fin.append P T)) := by
          rw [hA]
          simp
        exact (linearIndependent_finCons.mp hlin).2 hmem
      rw [fourierCoeff_zoomLevel_succ_eq_zero_of_not_linearIndependent B hF hdep]
      simp
    rw [hsum_zero]
    exact hrhs_nonneg
  · rw [sum_fourierCoeff_zoomLevel_three_fixedCharacters_sq_eq_independent_sum B P hF]
    exact sum_fourierCoeff_zoomLevel_three_fixedCharacters_independent_sq_le_j3_paper
      B hB hA P hF hpr h01

/--
For any fixed prefix, the positive zoom-level completion sum is supported
exactly on independent completions of that prefix.
-/
theorem sum_fourierCoeff_zoomLevel_succ_fixedPrefix_sq_eq_independent_sum
    {p q n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) {A : V} (P : Fin p → V)
    {F : HVertex (Fin (((p + q) + 1) + n)) V → ℝ} (hF : BasisInvariant F) :
    (∑ T : Fin q → V,
        (fourierCoeff B (zoomLevel ((p + q) + 1) n F)
          (Fin.cons A (Fin.append P T))) ^ 2) =
      ∑ T : fixedPrefixIndependentCompletions (q := q) A P,
        (fourierCoeff B (zoomLevel ((p + q) + 1) n F)
          (Fin.cons A (Fin.append P T.1))) ^ 2 := by
  classical
  let pred : (Fin q → V) → Prop := fun T =>
    LinearIndependent F2 (Fin.cons A (Fin.append P T))
  calc
    (∑ T : Fin q → V,
        (fourierCoeff B (zoomLevel ((p + q) + 1) n F)
          (Fin.cons A (Fin.append P T))) ^ 2)
        = ∑ T : Fin q → V,
            if pred T then
              (fourierCoeff B (zoomLevel ((p + q) + 1) n F)
                (Fin.cons A (Fin.append P T))) ^ 2
            else 0 := by
          apply Finset.sum_congr rfl
          intro T _
          by_cases hT : pred T
          · simp [hT]
          · rw [ite_eq_right hT]
            rw [fourierCoeff_zoomLevel_succ_eq_zero_of_not_linearIndependent B hF hT]
            simp
    _ = ∑ T : {T : Fin q → V // pred T},
        (fourierCoeff B (zoomLevel ((p + q) + 1) n F)
          (Fin.cons A (Fin.append P T.1))) ^ 2 := by
          rw [← Finset.sum_filter]
          rw [← Finset.sum_subtype_eq_sum_filter]
          have hfinset :
              Finset.subtype pred (Finset.univ : Finset (Fin q → V)) =
                (Finset.univ : Finset {T : Fin q → V // pred T}) := by
            ext T
            simp [pred]
          rw [hfinset]

/-- A nonnegative sum over independent completions is bounded by the full sum. -/
theorem sum_prefixIndependentCompletions_le_sum_of_nonneg
    {p q : ℕ} {V : Type u} [Fintype V] [AddCommGroup V] [Module F2 V]
    (P : Fin p → V) (g : (Fin q → V) → ℝ) (hg : ∀ T, 0 ≤ g T) :
    (∑ T : prefixIndependentCompletions (q := q) P, g T.1) ≤
      ∑ T : Fin q → V, g T := by
  classical
  let pred : (Fin q → V) → Prop := fun T => LinearIndependent F2 (Fin.append P T)
  have hsub_eq :
      (∑ T : prefixIndependentCompletions (q := q) P, g T.1) =
        ∑ T : Fin q → V, if pred T then g T else 0 := by
    calc
      (∑ T : prefixIndependentCompletions (q := q) P, g T.1)
          = ∑ T : {T : Fin q → V // pred T}, g T.1 := by
            rfl
      _ = ∑ T : Fin q → V, if pred T then g T else 0 := by
            rw [← Finset.sum_filter]
            rw [← Finset.sum_subtype_eq_sum_filter]
            have hfinset :
                Finset.subtype pred (Finset.univ : Finset (Fin q → V)) =
                  (Finset.univ : Finset {T : Fin q → V // pred T}) := by
              ext T
              simp [pred]
            rw [hfinset]
  rw [hsub_eq]
  apply Finset.sum_le_sum
  intro T _
  by_cases hT : pred T
  · simp [hT]
  · rw [ite_eq_right hT]
    exact hg T

/--
If a zoom-level fixed-prefix sub-sum is bounded, then the corresponding
zero-tail ambient coefficients over fixed-prefix completions obey the same
bound.  This is the finite transport used for the avoiding term in each
positive-`j` induction step.
-/
theorem sum_fixedPrefixIndependentCompletions_append_zero_sq_le_of_prefixZoomLevel
    {p q n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {B : Pairing V} (hB : PairingOrthogonal B)
    {A : V} {F : HVertex (Fin ((p + q) + n)) V → ℝ} (hF : BasisInvariant F)
    (P : Fin p → V) {bound : ℝ}
    (hprefix :
      (∑ T : prefixIndependentCompletions (q := q) P,
          (fourierCoeff B (zoomLevel (p + q) n F) (Fin.append P T.1)) ^ 2) ≤
        bound) :
    (∑ T : fixedPrefixIndependentCompletions (q := q) A P,
        (fourierCoeff B F (Fin.append (Fin.append P T.1) (fun _ : Fin n => 0))) ^ 2) ≤
      bound := by
  classical
  let predFixed : (Fin q → V) → Prop := fun T =>
    LinearIndependent F2 (Fin.cons A (Fin.append P T))
  let predPrefix : (Fin q → V) → Prop := fun T =>
    LinearIndependent F2 (Fin.append P T)
  let coeff : (Fin q → V) → ℝ := fun T =>
    (fourierCoeff B (zoomLevel (p + q) n F) (Fin.append P T)) ^ 2
  have hraw_eq :
      (∑ T : fixedPrefixIndependentCompletions (q := q) A P,
          (fourierCoeff B F (Fin.append (Fin.append P T.1) (fun _ : Fin n => 0))) ^ 2) =
        ∑ T : Fin q → V, if predFixed T then coeff T else 0 := by
    calc
      (∑ T : fixedPrefixIndependentCompletions (q := q) A P,
          (fourierCoeff B F (Fin.append (Fin.append P T.1) (fun _ : Fin n => 0))) ^ 2)
          = ∑ T : {T : Fin q → V // predFixed T}, coeff T.1 := by
            apply Finset.sum_congr rfl
            intro T _
            dsimp [coeff]
            have htail : LinearIndependent F2 (Fin.append P T.1) :=
              (linearIndependent_finCons.mp T.2).1
            have hzoom :
                fourierCoeff B (zoomLevel (p + q) n F) (Fin.append P T.1) =
                  fourierCoeff B F
                    (Fin.append (Fin.append P T.1) (fun _ : Fin n => 0)) :=
              fourierCoeff_zoomLevel_eq_fourierCoeff_append_zero_of_linearIndependent
                B hB hF htail
            rw [hzoom]
      _ = ∑ T : Fin q → V, if predFixed T then coeff T else 0 := by
            rw [← Finset.sum_filter]
            rw [← Finset.sum_subtype_eq_sum_filter]
            have hfinset :
                Finset.subtype predFixed (Finset.univ : Finset (Fin q → V)) =
                  (Finset.univ : Finset {T : Fin q → V // predFixed T}) := by
              ext T
              simp [predFixed]
            rw [hfinset]
  have hprefix_eq :
      (∑ T : prefixIndependentCompletions (q := q) P, coeff T.1) =
        ∑ T : Fin q → V, if predPrefix T then coeff T else 0 := by
    calc
      (∑ T : prefixIndependentCompletions (q := q) P, coeff T.1)
          = ∑ T : {T : Fin q → V // predPrefix T}, coeff T.1 := by
            rfl
      _ = ∑ T : Fin q → V, if predPrefix T then coeff T else 0 := by
            rw [← Finset.sum_filter]
            rw [← Finset.sum_subtype_eq_sum_filter]
            have hfinset :
                Finset.subtype predPrefix (Finset.univ : Finset (Fin q → V)) =
                  (Finset.univ : Finset {T : Fin q → V // predPrefix T}) := by
              ext T
              simp [predPrefix]
            rw [hfinset]
  have hraw_le_prefix :
      (∑ T : Fin q → V, if predFixed T then coeff T else 0) ≤
        ∑ T : Fin q → V, if predPrefix T then coeff T else 0 := by
    apply Finset.sum_le_sum
    intro T _
    by_cases hfixed : predFixed T
    · have hprefixT : predPrefix T := (linearIndependent_finCons.mp hfixed).1
      simp [hfixed, hprefixT]
    · by_cases hprefixT : predPrefix T
      · rw [ite_eq_right hfixed, ite_eq_left hprefixT]
        exact sq_nonneg _
      · simp [hfixed, hprefixT]
  rw [hraw_eq]
  have hprefix_if :
      (∑ T : Fin q → V, if predPrefix T then coeff T else 0) ≤ bound := by
    rw [← hprefix_eq]
    exact hprefix
  exact hraw_le_prefix.trans hprefix_if

/--
Three-coordinate fixed-prefix sub-sum form of the `j = 3` zoom-level estimate.

This is the lower-rank input needed for the next fixed-prefix induction step.
-/
theorem sum_fourierCoeff_zoomLevel_threePrefix_independent_sq_le_j3_paper
    {q n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin ((3 + q) + n)) V → ℝ} (hF : BasisInvariant F)
    {eps : ℝ} (hpr : HPseudorandom F (3 + q) eps)
    (h01 : ∀ x, F x = 0 ∨ F x = 1) (P : Fin 3 → V) :
    let lower : ℝ :=
      ((2 : ℝ) ^ (4 * (3 + q) * (3 + q)) * eps) /
        (2 : ℝ) ^ (((3 + q) + 3) * ((3 + q) + n))
    (∑ T : prefixIndependentCompletions (q := q) P,
        (fourierCoeff B (zoomLevel (3 + q) n F) (Fin.append P T.1)) ^ 2) ≤
      lower := by
  classical
  let lower : ℝ :=
    ((2 : ℝ) ^ (4 * (3 + q) * (3 + q)) * eps) /
      (2 : ℝ) ^ (((3 + q) + 3) * ((3 + q) + n))
  let Ptail : Fin 2 → V := fun i => P i.succ
  let hlen : (((2 + q) + 1) + n) = (3 + q) + n := by omega
  let hrank : 3 + q = (2 + q) + 1 := by omega
  let F0 : HVertex (Fin (((2 + q) + 1) + n)) V → ℝ := recastTupleFunction hlen F
  let pred : (Fin q → V) → Prop := fun T => LinearIndependent F2 (Fin.append P T)
  let coeff : (Fin q → V) → ℝ := fun T =>
    (fourierCoeff B (zoomLevel ((2 + q) + 1) n F0)
      (Fin.cons (P 0) (Fin.append Ptail T))) ^ 2
  have hF0 : BasisInvariant F0 := by
    dsimp [F0]
    exact recastTupleFunction_basisInvariant hlen hF
  have hpr0 : HPseudorandom F0 ((2 + q) + 1) eps := by
    dsimp [F0]
    exact HPseudorandom.recastTupleFunction hlen (hpr.mono_rank (by omega))
  have h010 : ∀ x : HVertex (Fin (((2 + q) + 1) + n)) V, F0 x = 0 ∨ F0 x = 1 := by
    intro x
    dsimp [F0]
    exact h01 (finTupleCast hlen x)
  have hfull :
      (∑ T : Fin q → V, coeff T) ≤ lower := by
    dsimp [coeff, lower, F0, Ptail]
    have hbound :=
      sum_fourierCoeff_zoomLevel_three_fixedCharacters_sq_le_j3_paper
        (q := q) (n := n) B hB (P 0) (fun i : Fin 2 => P i.succ)
        hF0 hpr0 h010
    rw [show 4 * ((2 + q) + 1) * ((2 + q) + 1) =
        4 * (3 + q) * (3 + q) by ring] at hbound
    rw [show (((2 + q) + 2 + 2) * (((2 + q) + 1) + n)) =
        ((3 + q) + 3) * ((3 + q) + n) by ring] at hbound
    exact hbound
  have hcoeff_cast (T : Fin q → V) :
      fourierCoeff B (zoomLevel (3 + q) n F) (Fin.append P T) =
        fourierCoeff B (zoomLevel ((2 + q) + 1) n F0)
          (Fin.cons (P 0) (Fin.append Ptail T)) := by
    have hfun :
        zoomLevel ((2 + q) + 1) n F0 =
          recastTupleFunction hrank.symm (zoomLevel (3 + q) n F) := by
      dsimp [F0, hlen, hrank]
      exact zoomLevel_recastTupleFunction_rank_eq (r₁ := 3 + q)
        (r₂ := (2 + q) + 1) (n := n) (by omega) F
    have hfun' :
        zoomLevel (3 + q) n F =
          recastTupleFunction hrank (zoomLevel ((2 + q) + 1) n F0) := by
      rw [hfun]
      rw [recastTupleFunction_recastTupleFunction]
      simp
    calc
      fourierCoeff B (zoomLevel (3 + q) n F) (Fin.append P T)
          = fourierCoeff B (recastTupleFunction hrank (zoomLevel ((2 + q) + 1) n F0))
              (Fin.append P T) := by
            rw [hfun']
      _ = fourierCoeff B (zoomLevel ((2 + q) + 1) n F0)
              (finTupleCast hrank (Fin.append P T)) := by
            rw [fourierCoeff_recastTupleFunction hrank]
      _ = fourierCoeff B (zoomLevel ((2 + q) + 1) n F0)
              (Fin.cons (P 0) (Fin.append Ptail T)) := by
            dsimp [Ptail]
            rw [finTupleCast_append_succ_prefix_eq_cons_append (s := 2) (t := q) P T]
  have hsub_eq :
      (∑ T : prefixIndependentCompletions (q := q) P,
          (fourierCoeff B (zoomLevel (3 + q) n F) (Fin.append P T.1)) ^ 2) =
        ∑ T : Fin q → V, if pred T then coeff T else 0 := by
    calc
      (∑ T : prefixIndependentCompletions (q := q) P,
          (fourierCoeff B (zoomLevel (3 + q) n F) (Fin.append P T.1)) ^ 2)
          = ∑ T : {T : Fin q → V // pred T}, coeff T.1 := by
            apply Finset.sum_congr rfl
            intro T _
            dsimp [coeff]
            rw [hcoeff_cast T.1]
      _ = ∑ T : Fin q → V, if pred T then coeff T else 0 := by
            rw [← Finset.sum_filter]
            rw [← Finset.sum_subtype_eq_sum_filter]
            have hfinset :
                Finset.subtype pred (Finset.univ : Finset (Fin q → V)) =
                  (Finset.univ : Finset {T : Fin q → V // pred T}) := by
              ext T
              simp [pred]
            rw [hfinset]
  have hsub_le_full :
      (∑ T : Fin q → V, if pred T then coeff T else 0) ≤
        ∑ T : Fin q → V, coeff T := by
    apply Finset.sum_le_sum
    intro T _
    by_cases hT : pred T
    · simp [hT]
    · rw [ite_eq_right hT]
      exact sq_nonneg _
  dsimp only
  rw [hsub_eq]
  exact hsub_le_full.trans hfull

end Grassmann.Pseudorandom
