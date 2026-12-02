import Grassmann.Pseudorandom.Zoom.Lemma319.FourierCoeffRecastTuple

/-!
# Single-tail `j = 1` estimate

The `j = 1` single-tail and fixed-character estimates of TR18-006 Lemma 3.19, with the paper's
constants, for recursive zoom levels; their one-fixed-prefix forms; and the `j = 2`
one-fixed-prefix ambient single-tail estimate in component form.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open scoped BigOperators
open Boolean

universe u


/--
The `j = 1` single-tail estimate for Lemma 3.19, with the paper's constant.

This combines the Lemma 3.4/Cauchy–Schwarz step, the lower `j = 0` estimates, and the
coarse constant arithmetic into the bound with factor `2^(4(r+1)^2)`.
-/
theorem sum_fourierCoeff_single_tail_sq_le_j1_paper
    {r n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    {B : Pairing V} (hB : PairingOrthogonal B)
    {A : V} (hA : A ≠ 0) {F : HVertex (Fin (r + n)) V → ℝ} (hF : BasisInvariant F)
    {eps : ℝ} (hpr : HPseudorandom F (r + 1) eps) (h01 : ∀ x, F x = 0 ∨ F x = 1)
    (target : Fin n) (hn : 0 < n) :
    (∑ T : consIndependentFrequencies (r := r) A,
        (fourierCoeff B F (Fin.append T.1 (Pi.single target A))) ^ 2) ≤
      (((2 : ℝ) ^ (4 * (r + 1) * (r + 1)) * eps) /
        (2 : ℝ) ^ ((r + 2) * (r + n))) := by
  have heps_nonneg : 0 ≤ eps := by
    have havg_nonneg : 0 ≤ Probability.avg F := by
      apply Probability.avg_nonneg
      intro x
      rcases h01 x with hx | hx <;> simp [hx]
    exact havg_nonneg.trans hpr.avg_le_eps
  exact (sum_fourierCoeff_single_tail_sq_le_j1_components
    hB hA hF hpr h01 target hn).trans
      (zoomOutCrudeFactor_j1_components_le_paper r n heps_nonneg)

/--
The `j = 1` fixed-character estimate for zoom-level coefficients, with the paper's constant.

`sum_fourierCoeff_single_tail_sq_le_j1_paper` bounds single-tail ambient coefficients.  This
theorem uses Lemma 3.18 and span-invariance of Fourier coefficients to transport that
bound to coefficients of `zoomLevel (r + 1) n F` with first character fixed to
`A`, summing over independent remaining prefixes.
-/
theorem sum_fourierCoeff_zoomLevel_succ_fixedCharacter_independent_sq_le_j1_paper
    {r n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {A : V} (hA : A ≠ 0)
    {F : HVertex (Fin ((r + 1) + n)) V → ℝ} (hF : BasisInvariant F)
    {eps : ℝ} (hpr : HPseudorandom F (r + 1) eps)
    (h01 : ∀ x, F x = 0 ∨ F x = 1) :
    (∑ T : consIndependentFrequencies (r := r) A,
        (fourierCoeff B (zoomLevel (r + 1) n F) (Fin.cons A T.1)) ^ 2) ≤
      (((2 : ℝ) ^ (4 * (r + 1) * (r + 1)) * eps) /
        (2 : ℝ) ^ ((r + 2) * ((r + 1) + n))) := by
  classical
  let hlen : r + (1 + n) = (r + 1) + n := by omega
  let F0 : HVertex (Fin (r + (1 + n))) V → ℝ := recastTupleFunction hlen F
  let target : Fin (1 + n) := ⟨0, by omega⟩
  have hF0 : BasisInvariant F0 := by
    dsimp [F0]
    exact recastTupleFunction_basisInvariant hlen hF
  have hpr0 : HPseudorandom F0 (r + 1) eps := by
    dsimp [F0]
    exact HPseudorandom.recastTupleFunction hlen hpr
  have h010 : ∀ x : HVertex (Fin (r + (1 + n))) V, F0 x = 0 ∨ F0 x = 1 := by
    intro x
    dsimp [F0]
    exact h01 (finTupleCast hlen x)
  have hsingle :=
    sum_fourierCoeff_single_tail_sq_le_j1_paper
      (r := r) (n := 1 + n) hB hA hF0 hpr0 h010 target (by omega)
  have hcoeff (T : consIndependentFrequencies (r := r) A) :
      fourierCoeff B (zoomLevel (r + 1) n F) (Fin.cons A T.1) =
        fourierCoeff B F0 (Fin.append T.1 (Pi.single target A)) := by
    have hzoom :
        fourierCoeff B (zoomLevel (r + 1) n F) (Fin.cons A T.1) =
          fourierCoeff B F (Fin.append (Fin.cons A T.1) (fun _ : Fin n => 0)) :=
      fourierCoeff_zoomLevel_eq_fourierCoeff_append_zero_of_linearIndependent
        B hB hF T.2
    have hrecast :
        fourierCoeff B F0 (Fin.append T.1 (Pi.single target A)) =
          fourierCoeff B F
            (finTupleCast hlen (Fin.append T.1 (Pi.single target A))) := by
      dsimp [F0]
      rw [fourierCoeff_recastTupleFunction hlen]
    have hspan :
        Submodule.span F2
            (Set.range (Fin.append (Fin.cons A T.1) (fun _ : Fin n => 0))) =
          Submodule.span F2
            (Set.range (finTupleCast hlen (Fin.append T.1 (Pi.single target A)))) := by
      calc
        Submodule.span F2
            (Set.range (Fin.append (Fin.cons A T.1) (fun _ : Fin n => 0)))
            = Submodule.span F2 (Set.range (Fin.cons A T.1)) := by
              rw [span_range_append_zero_frequency]
        _ = Submodule.span F2 (Set.range (Fin.append T.1 (Pi.single target A))) := by
              rw [span_range_append_single_tail_frequency A T.1 target]
        _ = Submodule.span F2
              (Set.range (finTupleCast hlen (Fin.append T.1 (Pi.single target A)))) := by
              rw [span_range_finTupleCast hlen]
    have hsame :
        fourierCoeff B F (Fin.append (Fin.cons A T.1) (fun _ : Fin n => 0)) =
          fourierCoeff B F
            (finTupleCast hlen (Fin.append T.1 (Pi.single target A))) :=
      fourierCoeff_eq_of_span_eq B hF hspan
    calc
      fourierCoeff B (zoomLevel (r + 1) n F) (Fin.cons A T.1)
          = fourierCoeff B F (Fin.append (Fin.cons A T.1) (fun _ : Fin n => 0)) := hzoom
      _ = fourierCoeff B F
            (finTupleCast hlen (Fin.append T.1 (Pi.single target A))) := hsame
      _ = fourierCoeff B F0 (Fin.append T.1 (Pi.single target A)) := hrecast.symm
  have hsum_eq :
      (∑ T : consIndependentFrequencies (r := r) A,
          (fourierCoeff B (zoomLevel (r + 1) n F) (Fin.cons A T.1)) ^ 2) =
        ∑ T : consIndependentFrequencies (r := r) A,
          (fourierCoeff B F0 (Fin.append T.1 (Pi.single target A))) ^ 2 := by
    apply Finset.sum_congr rfl
    intro T _
    rw [hcoeff T]
  rw [hsum_eq]
  rw [← show r + (1 + n) = (r + 1) + n by omega]
  exact hsingle

/--
For positive zoom level `r + 1`, after fixing the first character, the
unrestricted square-sum over the remaining prefixes is exactly the sum over
independent completions.  Dependent completions vanish by Lemma 3.17.
-/
theorem sum_fourierCoeff_zoomLevel_succ_fixedCharacter_sq_eq_independent_sum
    {r n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) {F : HVertex (Fin ((r + 1) + n)) V → ℝ}
    (hF : BasisInvariant F) (A : V) :
    (∑ T : Fin r → V,
        (fourierCoeff B (zoomLevel (r + 1) n F) (Fin.cons A T)) ^ 2) =
      ∑ T : consIndependentFrequencies (r := r) A,
        (fourierCoeff B (zoomLevel (r + 1) n F) (Fin.cons A T.1)) ^ 2 := by
  classical
  let pred : (Fin r → V) → Prop := fun T => LinearIndependent F2 (Fin.cons A T)
  calc
    (∑ T : Fin r → V,
        (fourierCoeff B (zoomLevel (r + 1) n F) (Fin.cons A T)) ^ 2)
        = ∑ T : Fin r → V,
            if pred T then
              (fourierCoeff B (zoomLevel (r + 1) n F) (Fin.cons A T)) ^ 2
            else 0 := by
          apply Finset.sum_congr rfl
          intro T _
          by_cases hT : pred T
          · simp [hT]
          · rw [ite_eq_right hT]
            rw [fourierCoeff_zoomLevel_succ_eq_zero_of_not_linearIndependent B hF hT]
            simp
    _ = ∑ T : {T : Fin r → V // pred T},
        (fourierCoeff B (zoomLevel (r + 1) n F) (Fin.cons A T.1)) ^ 2 := by
          rw [← Finset.sum_filter]
          rw [← Finset.sum_subtype_eq_sum_filter]
          have hfinset :
              Finset.subtype pred (Finset.univ : Finset (Fin r → V)) =
                (Finset.univ : Finset {T : Fin r → V // pred T}) := by
            ext T
            simp [pred]
          rw [hfinset]

/--
The `j = 1` fixed-character estimate in the unrestricted form of
TR18-006 Lemma 3.19.

The nonzero-character case is the independent-completion estimate above plus
support reduction; if the fixed character is zero, every completion is dependent
and the whole Fourier sum vanishes.
-/
theorem sum_fourierCoeff_zoomLevel_succ_fixedCharacter_sq_le_j1_paper
    {r n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin ((r + 1) + n)) V → ℝ} (hF : BasisInvariant F)
    {eps : ℝ} (hpr : HPseudorandom F (r + 1) eps)
    (h01 : ∀ x, F x = 0 ∨ F x = 1) (A : V) :
    (∑ T : Fin r → V,
        (fourierCoeff B (zoomLevel (r + 1) n F) (Fin.cons A T)) ^ 2) ≤
      (((2 : ℝ) ^ (4 * (r + 1) * (r + 1)) * eps) /
        (2 : ℝ) ^ ((r + 2) * ((r + 1) + n))) := by
  classical
  have heps_nonneg : 0 ≤ eps := by
    have havg_nonneg : 0 ≤ Probability.avg F := by
      apply Probability.avg_nonneg
      intro x
      rcases h01 x with hx | hx <;> simp [hx]
    exact havg_nonneg.trans hpr.avg_le_eps
  have hrhs_nonneg :
      0 ≤ (((2 : ℝ) ^ (4 * (r + 1) * (r + 1)) * eps) /
        (2 : ℝ) ^ ((r + 2) * ((r + 1) + n))) := by
    exact div_nonneg (mul_nonneg (by positivity) heps_nonneg) (by positivity)
  by_cases hA : A = 0
  · have hsum_zero :
        (∑ T : Fin r → V,
            (fourierCoeff B (zoomLevel (r + 1) n F) (Fin.cons A T)) ^ 2) = 0 := by
      apply Finset.sum_eq_zero
      intro T _
      have hdep : ¬ LinearIndependent F2 (Fin.cons A T) := by
        intro hlin
        have hmem : A ∈ Submodule.span F2 (Set.range T) := by
          rw [hA]
          simp
        exact (linearIndependent_finCons.mp hlin).2 hmem
      rw [fourierCoeff_zoomLevel_succ_eq_zero_of_not_linearIndependent B hF hdep]
      simp
    rw [hsum_zero]
    exact hrhs_nonneg
  · rw [sum_fourierCoeff_zoomLevel_succ_fixedCharacter_sq_eq_independent_sum B hF A]
    exact sum_fourierCoeff_zoomLevel_succ_fixedCharacter_independent_sq_le_j1_paper
      B hB hA hF hpr h01

/--
One-fixed-prefix form of the `j = 1` zoom-level estimate.

The fixed-character estimate sums over all remaining frequencies.
This version restricts that sum to independent completions of a one-coordinate
prefix, which is the exact lower-rank restricted term in the `j = 2`
fixed-prefix induction step.
-/
theorem sum_fourierCoeff_zoomLevel_onePrefix_independent_sq_le_j1_paper
    {q n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin ((1 + q) + n)) V → ℝ} (hF : BasisInvariant F)
    {eps : ℝ} (hpr : HPseudorandom F (1 + q) eps)
    (h01 : ∀ x, F x = 0 ∨ F x = 1) (P : Fin 1 → V) :
    let lower : ℝ :=
      ((2 : ℝ) ^ (4 * (1 + q) * (1 + q)) * eps) /
        (2 : ℝ) ^ (((1 + q) + 1) * ((1 + q) + n))
    (∑ T : prefixIndependentCompletions (q := q) P,
        (fourierCoeff B (zoomLevel (1 + q) n F) (Fin.append P T.1)) ^ 2) ≤
      lower := by
  classical
  let lower : ℝ :=
    ((2 : ℝ) ^ (4 * (1 + q) * (1 + q)) * eps) /
      (2 : ℝ) ^ (((1 + q) + 1) * ((1 + q) + n))
  let hlen : (q + 1) + n = (1 + q) + n := by omega
  let hrank : 1 + q = q + 1 := by omega
  let F0 : HVertex (Fin ((q + 1) + n)) V → ℝ := recastTupleFunction hlen F
  let pred : (Fin q → V) → Prop := fun T => LinearIndependent F2 (Fin.append P T)
  let coeff : (Fin q → V) → ℝ := fun T =>
    (fourierCoeff B (zoomLevel (q + 1) n F0) (Fin.cons (P 0) T)) ^ 2
  have hF0 : BasisInvariant F0 := by
    dsimp [F0]
    exact recastTupleFunction_basisInvariant hlen hF
  have hpr0 : HPseudorandom F0 (q + 1) eps := by
    dsimp [F0]
    exact HPseudorandom.recastTupleFunction hlen (hpr.mono_rank (by omega))
  have h010 : ∀ x : HVertex (Fin ((q + 1) + n)) V, F0 x = 0 ∨ F0 x = 1 := by
    intro x
    dsimp [F0]
    exact h01 (finTupleCast hlen x)
  have hfull :
      (∑ T : Fin q → V, coeff T) ≤ lower := by
    dsimp [coeff, lower, F0]
    have hbound :=
      sum_fourierCoeff_zoomLevel_succ_fixedCharacter_sq_le_j1_paper
        (r := q) (n := n) B hB hF0 hpr0 h010 (P 0)
    rw [show 4 * (q + 1) * (q + 1) = 4 * (1 + q) * (1 + q) by ring] at hbound
    rw [show (q + 2) * (q + 1 + n) =
        ((1 + q) + 1) * ((1 + q) + n) by ring] at hbound
    exact hbound
  have hcoeff_cast (T : Fin q → V) :
      fourierCoeff B (zoomLevel (1 + q) n F) (Fin.append P T) =
        fourierCoeff B (zoomLevel (q + 1) n F0) (Fin.cons (P 0) T) := by
    have hfun :
        zoomLevel (q + 1) n F0 =
          recastTupleFunction hrank.symm (zoomLevel (1 + q) n F) := by
      dsimp [F0, hlen, hrank]
      exact zoomLevel_recastTupleFunction_rank_eq (r₁ := 1 + q) (r₂ := q + 1)
        (n := n) (by omega) F
    symm
    calc
      fourierCoeff B (zoomLevel (q + 1) n F0) (Fin.cons (P 0) T)
          = fourierCoeff B (recastTupleFunction hrank.symm (zoomLevel (1 + q) n F))
              (Fin.cons (P 0) T) := by
            rw [hfun]
      _ = fourierCoeff B (zoomLevel (1 + q) n F)
              (finTupleCast hrank.symm (Fin.cons (P 0) T)) := by
            rw [fourierCoeff_recastTupleFunction hrank.symm]
      _ = fourierCoeff B (zoomLevel (1 + q) n F) (Fin.append P T) := by
            rw [finTupleCast_cons_eq_append_one P T]
  have hsub_eq :
      (∑ T : prefixIndependentCompletions (q := q) P,
          (fourierCoeff B (zoomLevel (1 + q) n F) (Fin.append P T.1)) ^ 2) =
        ∑ T : Fin q → V, if pred T then coeff T else 0 := by
    calc
      (∑ T : prefixIndependentCompletions (q := q) P,
          (fourierCoeff B (zoomLevel (1 + q) n F) (Fin.append P T.1)) ^ 2)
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

/--
Zero-tail ambient coefficients over fixed-prefix completions are controlled by
the one-prefix `j = 1` zoom-level estimate.

The fixed first character `A` is only used to guarantee that each retained
completion has an independent one-coordinate prefix, so the zero-tail ambient
coefficient is a zoom-level coefficient.
-/
theorem sum_fixedPrefixIndependentCompletions_append_zero_sq_le_onePrefix_j1_paper
    {q n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    {B : Pairing V} (hB : PairingOrthogonal B)
    {A : V} {F : HVertex (Fin ((1 + q) + n)) V → ℝ} (hF : BasisInvariant F)
    {eps : ℝ} (hpr : HPseudorandom F (1 + q) eps)
    (h01 : ∀ x, F x = 0 ∨ F x = 1) (P : Fin 1 → V) :
    let lower : ℝ :=
      ((2 : ℝ) ^ (4 * (1 + q) * (1 + q)) * eps) /
        (2 : ℝ) ^ (((1 + q) + 1) * ((1 + q) + n))
    (∑ T : fixedPrefixIndependentCompletions (q := q) A P,
        (fourierCoeff B F (Fin.append (Fin.append P T.1) (fun _ : Fin n => 0))) ^ 2) ≤
      lower := by
  classical
  let lower : ℝ :=
    ((2 : ℝ) ^ (4 * (1 + q) * (1 + q)) * eps) /
      (2 : ℝ) ^ (((1 + q) + 1) * ((1 + q) + n))
  let predFixed : (Fin q → V) → Prop := fun T =>
    LinearIndependent F2 (Fin.cons A (Fin.append P T))
  let predPrefix : (Fin q → V) → Prop := fun T =>
    LinearIndependent F2 (Fin.append P T)
  let coeff : (Fin q → V) → ℝ := fun T =>
    (fourierCoeff B (zoomLevel (1 + q) n F) (Fin.append P T)) ^ 2
  have hprefix :
      (∑ T : prefixIndependentCompletions (q := q) P, coeff T.1) ≤ lower := by
    dsimp [coeff, lower]
    exact sum_fourierCoeff_zoomLevel_onePrefix_independent_sq_le_j1_paper
      B hB hF hpr h01 P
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
                fourierCoeff B (zoomLevel (1 + q) n F) (Fin.append P T.1) =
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
  dsimp only
  rw [hraw_eq]
  have hprefix_if :
      (∑ T : Fin q → V, if predPrefix T then coeff T else 0) ≤ lower := by
    rw [← hprefix_eq]
    exact hprefix
  exact hraw_le_prefix.trans hprefix_if

/--
The `j = 2` one-fixed-prefix ambient single-tail estimate, in component form.

This is the first nontrivial fixed-prefix instance of the Lemma 3.19 induction:
the restricted hyperplane term is controlled by the lower `j = 1` theorem over
the orthogonal hyperplane, and the avoiding term is controlled by the lower
`j = 1` theorem after summing over the two shifted one-coordinate prefixes.
-/
theorem sum_fourierCoeff_single_tail_fixedPrefix_one_sq_le_j2_components
    {q n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    {B : Pairing V} (hB : PairingOrthogonal B)
    {A : V} (hA : A ≠ 0) {F : HVertex (Fin ((1 + q) + n)) V → ℝ}
    (hF : BasisInvariant F) {eps : ℝ}
    (hpr : HPseudorandom F ((1 + q) + 1) eps)
    (h01 : ∀ x, F x = 0 ∨ F x = 1) (P : Fin 1 → V)
    (target : Fin n) (hn : 0 < n) :
    let lower : ℝ :=
      ((2 : ℝ) ^ (4 * (1 + q) * (1 + q)) * eps) /
        (2 : ℝ) ^ (((1 + q) + 1) * ((1 + q) + n))
    (∑ T : fixedPrefixIndependentCompletions (q := q) A P,
        (fourierCoeff B F (Fin.append (Fin.append P T.1) (Pi.single target A))) ^ 2) ≤
      zoomOutCrudeFactor (1 + q) n *
        (((2 ^ q : ℕ) : ℝ) * lower +
          ((2 ^ q : ℕ) : ℝ) * (((2 ^ 1 : ℕ) : ℝ) * lower)) := by
  classical
  let W : Submodule F2 V := orthogonalSubmodule B A
  let lower : ℝ :=
    ((2 : ℝ) ^ (4 * (1 + q) * (1 + q)) * eps) /
      (2 : ℝ) ^ (((1 + q) + 1) * ((1 + q) + n))
  let restrictedZoomSum : ℝ :=
    ∑ S : prefixIndependentCompletions (q := q) (submoduleFrequencyTuple B W P),
      (fourierCoeff (selfDualPairing W)
        (zoomLevel (1 + q) n (submoduleTupleRestriction F W))
        (Fin.append (submoduleFrequencyTuple B W P) S.1)) ^ 2
  let shiftedAvoidingSum : ℝ :=
    ∑ b : Fin 1 → F2,
      ∑ T : fixedPrefixIndependentCompletions (q := q) A
          (orthogonalToggleFrequency A P b),
        (fourierCoeff B F
          (Fin.append (Fin.append (orthogonalToggleFrequency A P b) T.1)
            (fun _ : Fin n => 0))) ^ 2
  have hbase :=
    sum_fixedPrefixIndependentCompletions_single_tail_sq_le_crude_induction
      (p := 1) (q := q) (n := n) (A := A) hB hA hF P target hn
  have hGW : BasisInvariant (submoduleTupleRestriction F W) := by
    dsimp [W]
    exact submoduleTupleRestriction_basisInvariant hF (orthogonalSubmodule B A)
  have hprW : HPseudorandom (submoduleTupleRestriction F W) (1 + q) eps := by
    dsimp [W]
    exact HPseudorandom.orthogonalRestriction_succ hB hA hpr
  have h01W : ∀ x : HVertex (Fin ((1 + q) + n)) W,
      submoduleTupleRestriction F W x = 0 ∨ submoduleTupleRestriction F W x = 1 := by
    intro x
    exact h01 (fun i => ((x i : W) : V))
  have hrestricted : restrictedZoomSum ≤ lower := by
    dsimp [restrictedZoomSum, lower, W]
    exact sum_fourierCoeff_zoomLevel_onePrefix_independent_sq_le_j1_paper
      (selfDualPairing (orthogonalSubmodule B A))
      (selfDualPairing_orthogonal (orthogonalSubmodule B A))
      hGW hprW h01W
      (submoduleFrequencyTuple B (orthogonalSubmodule B A) P)
  have hprLower : HPseudorandom F (1 + q) eps := hpr.mono_rank (by omega)
  have hshifted_each : ∀ b : Fin 1 → F2,
      (∑ T : fixedPrefixIndependentCompletions (q := q) A
          (orthogonalToggleFrequency A P b),
        (fourierCoeff B F
          (Fin.append (Fin.append (orthogonalToggleFrequency A P b) T.1)
            (fun _ : Fin n => 0))) ^ 2) ≤ lower := by
    intro b
    dsimp [lower]
    exact sum_fixedPrefixIndependentCompletions_append_zero_sq_le_onePrefix_j1_paper
      hB hF hprLower h01 (orthogonalToggleFrequency A P b)
  have hshifted : shiftedAvoidingSum ≤ ((2 ^ 1 : ℕ) : ℝ) * lower := by
    calc
      shiftedAvoidingSum
          ≤ ∑ _b : Fin 1 → F2, lower := by
            dsimp [shiftedAvoidingSum]
            exact Finset.sum_le_sum fun b _ => hshifted_each b
      _ = ((Fintype.card (Fin 1 → F2) : ℝ) * lower) := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      _ = ((2 ^ 1 : ℕ) : ℝ) * lower := by
            rw [card_fin_fun_f2]
  have hinner :
      ((2 ^ q : ℕ) : ℝ) * restrictedZoomSum +
          ((2 ^ q : ℕ) : ℝ) * shiftedAvoidingSum ≤
        ((2 ^ q : ℕ) : ℝ) * lower +
          ((2 ^ q : ℕ) : ℝ) * (((2 ^ 1 : ℕ) : ℝ) * lower) := by
    exact add_le_add
      (mul_le_mul_of_nonneg_left hrestricted (by positivity))
      (mul_le_mul_of_nonneg_left hshifted (by positivity))
  dsimp only
  calc
    (∑ T : fixedPrefixIndependentCompletions (q := q) A P,
        (fourierCoeff B F (Fin.append (Fin.append P T.1) (Pi.single target A))) ^ 2)
        ≤ zoomOutCrudeFactor (1 + q) n *
          (((2 ^ q : ℕ) : ℝ) * restrictedZoomSum +
            ((2 ^ q : ℕ) : ℝ) * shiftedAvoidingSum) := by
          exact hbase
    _ ≤ zoomOutCrudeFactor (1 + q) n *
        (((2 ^ q : ℕ) : ℝ) * lower +
          ((2 ^ q : ℕ) : ℝ) * (((2 ^ 1 : ℕ) : ℝ) * lower)) := by
          exact mul_le_mul_of_nonneg_left hinner (zoomOutCrudeFactor_nonneg (1 + q) n)

end Grassmann.Pseudorandom
