import Grassmann.Pseudorandom.Zoom.Lemma319.ThreePrefixZeroTailBound

/-!
# Single-tail `j = 5` estimate

The `j = 5` case of TR18-006 Lemma 3.19 with four fixed prefix characters and a single tail
character, stated with the paper's right-hand side, first for the ambient function and then for
the zoom-level coefficients. The file also proves the rank-one case `r = j = 1` of the lemma
(one fixed character, empty tail) and its sum over all characters.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open scoped BigOperators
open Boolean

universe u


/-- The `j = 5` single-tail estimate with four fixed prefix characters `P`, in the paper's form:
the Fourier mass at `(P, T, A·e_target)`, summed over independent completions `T`, is at most
`2^(4 (4+q+1)^2) ε / 2^((4+q+4+2)(4+q+n))`. -/
theorem sum_fourierCoeff_single_tail_fixedPrefix_four_sq_le_j5_paper
    {q n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    {B : Pairing V} (hB : PairingOrthogonal B)
    {A : V} (hA : A ≠ 0) {F : HVertex (Fin ((4 + q) + n)) V → ℝ}
    (hF : BasisInvariant F) {eps : ℝ}
    (hpr : HPseudorandom F ((4 + q) + 1) eps)
    (h01 : ∀ x, F x = 0 ∨ F x = 1) (P : Fin 4 → V)
    (target : Fin n) (hn : 0 < n) :
    (∑ T : fixedPrefixIndependentCompletions (q := q) A P,
        (fourierCoeff B F (Fin.append (Fin.append P T.1) (Pi.single target A))) ^ 2) ≤
      (((2 : ℝ) ^ (4 * ((4 + q) + 1) * ((4 + q) + 1)) * eps) /
        (2 : ℝ) ^ (((4 + q) + 4 + 2) * ((4 + q) + n))) := by
  have heps_nonneg : 0 ≤ eps := by
    have havg_nonneg : 0 ≤ Probability.avg F := by
      apply Probability.avg_nonneg
      intro x
      rcases h01 x with hx | hx <;> simp [hx]
    exact havg_nonneg.trans hpr.avg_le_eps
  exact (sum_fourierCoeff_single_tail_fixedPrefix_four_sq_le_j5_components
    hB hA hF hpr h01 P target hn).trans
      (zoomOutCrudeFactor_fixedPrefix_components_le_paper 4 q n heps_nonneg)

/--
The `j = 5` fixed-prefix estimate for the zoom-level coefficients of `zoomLevel (4+q+1) n F`,
with the sum restricted to independent completions `T` of `(A, P)`.
-/
theorem sum_fourierCoeff_zoomLevel_five_fixedCharacters_independent_sq_le_j5_paper
    {q n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {A : V} (hA : A ≠ 0) (P : Fin 4 → V)
    {F : HVertex (Fin (((4 + q) + 1) + n)) V → ℝ} (hF : BasisInvariant F)
    {eps : ℝ} (hpr : HPseudorandom F ((4 + q) + 1) eps)
    (h01 : ∀ x, F x = 0 ∨ F x = 1) :
    (∑ T : fixedPrefixIndependentCompletions (q := q) A P,
        (fourierCoeff B (zoomLevel ((4 + q) + 1) n F)
          (Fin.cons A (Fin.append P T.1))) ^ 2) ≤
      (((2 : ℝ) ^ (4 * ((4 + q) + 1) * ((4 + q) + 1)) * eps) /
        (2 : ℝ) ^ (((4 + q) + 4 + 2) * (((4 + q) + 1) + n))) := by
  classical
  let hlen : (4 + q) + (1 + n) = ((4 + q) + 1) + n := by omega
  let F0 : HVertex (Fin ((4 + q) + (1 + n))) V → ℝ := recastTupleFunction hlen F
  let target : Fin (1 + n) := ⟨0, by omega⟩
  have hF0 : BasisInvariant F0 := by
    dsimp [F0]
    exact recastTupleFunction_basisInvariant hlen hF
  have hpr0 : HPseudorandom F0 ((4 + q) + 1) eps := by
    dsimp [F0]
    exact HPseudorandom.recastTupleFunction hlen hpr
  have h010 : ∀ x : HVertex (Fin ((4 + q) + (1 + n))) V, F0 x = 0 ∨ F0 x = 1 := by
    intro x
    dsimp [F0]
    exact h01 (finTupleCast hlen x)
  have hsingle :=
    sum_fourierCoeff_single_tail_fixedPrefix_four_sq_le_j5_paper
      (q := q) (n := 1 + n) hB hA hF0 hpr0 h010 P target (by omega)
  have hcoeff (T : fixedPrefixIndependentCompletions (q := q) A P) :
      fourierCoeff B (zoomLevel ((4 + q) + 1) n F)
          (Fin.cons A (Fin.append P T.1)) =
        fourierCoeff B F0 (Fin.append (Fin.append P T.1) (Pi.single target A)) := by
    have hzoom :
        fourierCoeff B (zoomLevel ((4 + q) + 1) n F)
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
      fourierCoeff B (zoomLevel ((4 + q) + 1) n F)
          (Fin.cons A (Fin.append P T.1))
          = fourierCoeff B F
              (Fin.append (Fin.cons A (Fin.append P T.1)) (fun _ : Fin n => 0)) := hzoom
      _ = fourierCoeff B F
            (finTupleCast hlen (Fin.append (Fin.append P T.1) (Pi.single target A))) := hsame
      _ = fourierCoeff B F0 (Fin.append (Fin.append P T.1) (Pi.single target A)) :=
            hrecast.symm
  have hsum_eq :
      (∑ T : fixedPrefixIndependentCompletions (q := q) A P,
          (fourierCoeff B (zoomLevel ((4 + q) + 1) n F)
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
        ≤ (((2 : ℝ) ^ (4 * ((4 + q) + 1) * ((4 + q) + 1)) * eps) /
            (2 : ℝ) ^ (((4 + q) + 4 + 2) * ((4 + q) + (1 + n)))) := hsingle
    _ = (((2 : ℝ) ^ (4 * ((4 + q) + 1) * ((4 + q) + 1)) * eps) /
        (2 : ℝ) ^ (((4 + q) + 4 + 2) * (((4 + q) + 1) + n))) := by
          rw [show (4 + q) + (1 + n) = ((4 + q) + 1) + n by omega]

/-- The `j = 5` fixed-prefix zoom-level estimate with the sum over all completions
`T : Fin q → V`; dependent completions contribute zero coefficients. -/
theorem sum_fourierCoeff_zoomLevel_five_fixedCharacters_sq_le_j5_paper
    {q n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (A : V) (P : Fin 4 → V)
    {F : HVertex (Fin (((4 + q) + 1) + n)) V → ℝ} (hF : BasisInvariant F)
    {eps : ℝ} (hpr : HPseudorandom F ((4 + q) + 1) eps)
    (h01 : ∀ x, F x = 0 ∨ F x = 1) :
    (∑ T : Fin q → V,
        (fourierCoeff B (zoomLevel ((4 + q) + 1) n F)
          (Fin.cons A (Fin.append P T))) ^ 2) ≤
      (((2 : ℝ) ^ (4 * ((4 + q) + 1) * ((4 + q) + 1)) * eps) /
        (2 : ℝ) ^ (((4 + q) + 4 + 2) * (((4 + q) + 1) + n))) := by
  classical
  have heps_nonneg : 0 ≤ eps := by
    have havg_nonneg : 0 ≤ Probability.avg F := by
      apply Probability.avg_nonneg
      intro x
      rcases h01 x with hx | hx <;> simp [hx]
    exact havg_nonneg.trans hpr.avg_le_eps
  have hrhs_nonneg :
      0 ≤ (((2 : ℝ) ^ (4 * ((4 + q) + 1) * ((4 + q) + 1)) * eps) /
        (2 : ℝ) ^ (((4 + q) + 4 + 2) * (((4 + q) + 1) + n))) := by
    exact div_nonneg (mul_nonneg (by positivity) heps_nonneg) (by positivity)
  by_cases hA : A = 0
  · have hsum_zero :
        (∑ T : Fin q → V,
            (fourierCoeff B (zoomLevel ((4 + q) + 1) n F)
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
  · rw [sum_fourierCoeff_zoomLevel_succ_fixedPrefix_sq_eq_independent_sum B P hF]
    exact sum_fourierCoeff_zoomLevel_five_fixedCharacters_independent_sq_le_j5_paper
      B hB hA P hF hpr h01

/--
The rank-one, one-fixed-character case of TR18-006 Lemma 3.19.

For `f_=1` and every character `A`, the squared zoom-level coefficient at `A` is at most
`2^4 ε / 2^(2 (1 + n))`, where `ε` is the pseudorandomness parameter.
-/
theorem fourierCoeff_zoomLevel_one_sq_le_fixedCharacter
    {n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin (1 + n)) V → ℝ} (hF : BasisInvariant F)
    {eps : ℝ} (hpr : HPseudorandom F 1 eps) (h01 : ∀ x, F x = 0 ∨ F x = 1)
    (A : V) :
    (fourierCoeff B (zoomLevel 1 n F) (fun _ : Fin 1 => A)) ^ 2 ≤
      ((2 : ℝ) ^ 4 * eps) / (2 : ℝ) ^ (2 * (1 + n)) := by
  classical
  have heps_nonneg : 0 ≤ eps := by
    have havg_nonneg : 0 ≤ Probability.avg F := by
      apply Probability.avg_nonneg
      intro x
      rcases h01 x with hx | hx <;> simp [hx]
    exact havg_nonneg.trans hpr.avg_le_eps
  have hrhs_nonneg :
      0 ≤ ((2 : ℝ) ^ 4 * eps) / (2 : ℝ) ^ (2 * (1 + n)) := by
    exact div_nonneg (mul_nonneg (by positivity) heps_nonneg) (by positivity)
  by_cases hA : A = 0
  · have hrank_lt : frequencyRank (fun _ : Fin 1 => A) < 1 := by
      rw [hA]
      have hzero : frequencyRank (fun _ : Fin 1 => (0 : V)) = 0 := by
        rw [frequencyRank_eq_zero_iff_forall_eq_zero]
        intro i
        rfl
      omega
    rw [fourierCoeff_zoomLevel_eq_zero_of_frequencyRank_lt B hF hrank_lt]
    simpa using hrhs_nonneg
  · let Tzero : consIndependentFrequencies (r := 0) A :=
      ⟨fun i : Fin 0 => Fin.elim0 i, by
        rw [linearIndependent_finCons]
        constructor
        · exact linearIndependent_empty_type
        · simpa using hA⟩
    have hsubsingleton : Subsingleton (consIndependentFrequencies (r := 0) A) := by
      refine ⟨fun T U => ?_⟩
      apply Subtype.ext
      funext i
      exact Fin.elim0 i
    have hsum_single
        (g : consIndependentFrequencies (r := 0) A → ℝ) :
        (∑ T : consIndependentFrequencies (r := 0) A, g T) = g Tzero := by
      have := hsubsingleton
      apply Finset.sum_eq_single Tzero
      · intro T _ hT
        exact False.elim (hT (Subsingleton.elim T Tzero))
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ Tzero))
    have hzoomCoeff :
        fourierCoeff B (zoomLevel 1 n F) (fun _ : Fin 1 => A) =
          fourierCoeff B F (Fin.append (fun _ : Fin 1 => A) (fun _ : Fin n => 0)) := by
      let Tone : Fin 1 → V := fun _ => A
      have hTone : LinearIndependent F2 Tone := by
        rw [linearIndependent_unique_iff]
        simpa [Tone] using hA
      exact fourierCoeff_zoomLevel_eq_fourierCoeff_append_zero_of_linearIndependent
        B hB hF hTone
    have hambientCoeffBound :
        (fourierCoeff B F (Fin.append (fun _ : Fin 1 => A) (fun _ : Fin n => 0))) ^ 2 ≤
          zoomOutCrudeFactor 0 (1 + n) * (2 * eps) := by
      let hlen : 0 + (1 + n) = 1 + n := Nat.zero_add (1 + n)
      let F0 : HVertex (Fin (0 + (1 + n))) V → ℝ := recastTupleFunction hlen F
      let target : Fin (1 + n) := ⟨0, by omega⟩
      have hF0 : BasisInvariant F0 := by
        dsimp [F0]
        exact recastTupleFunction_basisInvariant hlen hF
      have hpr0 : HPseudorandom F0 1 eps := by
        dsimp [F0]
        exact HPseudorandom.recastTupleFunction hlen hpr
      have h010 : ∀ x : HVertex (Fin (0 + (1 + n))) V, F0 x = 0 ∨ F0 x = 1 := by
        intro x
        dsimp [F0]
        exact h01 (finTupleCast hlen x)
      have hbase :=
        sum_fourierCoeff_single_tail_sq_le_crude_collapsed_pseudorandom
          (r := 0) (n := 1 + n) hB hA hF0 hpr0 h010 target (by omega)
      have hsingleFreq :
          finTupleCast hlen (Fin.append Tzero.1 (Pi.single target A)) =
            Fin.append (fun _ : Fin 1 => A) (fun _ : Fin n => 0) := by
        ext i
        refine Fin.addCases (m := 1) (n := n) (fun j => ?_) (fun j => ?_) i
        · fin_cases j
          simp [finTupleCast, Tzero, target]
          rw [show (Fin.castAdd n (0 : Fin 1) : Fin (1 + n)) = 0 by
            ext
            simp]
          simp
        · simp [finTupleCast, Tzero, target, Fin.natAdd]
          change 0 = Fin.append (fun _ : Fin 1 => A) (fun _ : Fin n => 0) (Fin.natAdd 1 j)
          simp
      have hzeroFreq :
          finTupleCast hlen (Fin.append Tzero.1 (fun _ : Fin (1 + n) => 0)) =
            fun _ : Fin (1 + n) => (0 : V) := by
        ext i
        refine Fin.addCases (m := 1) (n := n) (fun j => ?_) (fun j => ?_) i
        · fin_cases j
          simp [finTupleCast, Tzero]
        · simp [finTupleCast, Tzero]
      have hzeroTail :
          (∑ T : consIndependentFrequencies (r := 0) A,
              (fourierCoeff B F0 (Fin.append T.1 (fun _ : Fin (1 + n) => 0))) ^ 2) ≤
            eps := by
        have hsum_zero :
            (∑ T : consIndependentFrequencies (r := 0) A,
                (fourierCoeff B F0 (Fin.append T.1 (fun _ : Fin (1 + n) => 0))) ^ 2) =
              (Probability.avg F) ^ 2 := by
          rw [hsum_single]
          rw [fourierCoeff_recastTupleFunction hlen]
          rw [hzeroFreq, fourierCoeff_zeroFrequency]
        have havg_nonneg : 0 ≤ Probability.avg F := by
          apply Probability.avg_nonneg
          intro x
          rcases h01 x with hx | hx <;> simp [hx]
        have havg_le_one : Probability.avg F ≤ 1 := by
          have hcomp_nonneg :
              0 ≤ Probability.avg (fun x : HVertex (Fin (1 + n)) V => 1 - F x) := by
            apply Probability.avg_nonneg
            intro x
            rcases h01 x with hx | hx <;> simp [hx]
          have hcomp :
              Probability.avg (fun x : HVertex (Fin (1 + n)) V => 1 - F x) =
                1 - Probability.avg F := by
            rw [Probability.avg_sub, Probability.avg_const]
          nlinarith
        have hsq_le_avg : (Probability.avg F) ^ 2 ≤ Probability.avg F := by
          nlinarith
        rw [hsum_zero]
        exact hsq_le_avg.trans hpr.avg_le_eps
      have hleft_eq :
          (∑ T : consIndependentFrequencies (r := 0) A,
              (fourierCoeff B F0 (Fin.append T.1 (Pi.single target A))) ^ 2) =
            (fourierCoeff B F (Fin.append (fun _ : Fin 1 => A) (fun _ : Fin n => 0))) ^
              2 := by
        rw [hsum_single]
        rw [fourierCoeff_recastTupleFunction hlen]
        rw [hsingleFreq]
      have hinner :
          (((2 ^ 0 : ℕ) : ℝ) * eps +
              ((2 ^ 0 : ℕ) : ℝ) *
                ∑ T : consIndependentFrequencies (r := 0) A,
                  (fourierCoeff B F0 (Fin.append T.1 (fun _ : Fin (1 + n) => 0))) ^ 2) ≤
            2 * eps := by
        norm_num
        nlinarith [hzeroTail]
      calc
        (fourierCoeff B F (Fin.append (fun _ : Fin 1 => A) (fun _ : Fin n => 0))) ^ 2
            =
            (∑ T : consIndependentFrequencies (r := 0) A,
              (fourierCoeff B F0 (Fin.append T.1 (Pi.single target A))) ^ 2) := by
              rw [hleft_eq]
        _ ≤ zoomOutCrudeFactor 0 (1 + n) *
            ((((2 ^ 0 : ℕ) : ℝ) * eps +
              ((2 ^ 0 : ℕ) : ℝ) *
                ∑ T : consIndependentFrequencies (r := 0) A,
                  (fourierCoeff B F0 (Fin.append T.1 (fun _ : Fin (1 + n) => 0))) ^ 2)) :=
              hbase
        _ ≤ zoomOutCrudeFactor 0 (1 + n) * (2 * eps) := by
              exact mul_le_mul_of_nonneg_left hinner (zoomOutCrudeFactor_nonneg 0 (1 + n))
    have hfactor :
        zoomOutCrudeFactor 0 (1 + n) * (2 * eps) =
          ((2 : ℝ) ^ 4 * eps) / (2 : ℝ) ^ (2 * (1 + n)) := by
      have hpow_ne : (2 : ℝ) ^ (1 + n) ≠ 0 := by positivity
      have hpow_sq :
          ((2 : ℝ) ^ (1 + n)) ^ 2 = (2 : ℝ) ^ (2 * (1 + n)) := by
        rw [← pow_mul]
        have hmul : (1 + n) * 2 = 2 * (1 + n) := by omega
        rw [hmul]
      dsimp [zoomOutCrudeFactor]
      rw [pow_one]
      rw [← hpow_sq]
      field_simp [hpow_ne]
      ring
    calc
      (fourierCoeff B (zoomLevel 1 n F) (fun _ : Fin 1 => A)) ^ 2
          = (fourierCoeff B F
              (Fin.append (fun _ : Fin 1 => A) (fun _ : Fin n => 0))) ^ 2 := by
            rw [hzoomCoeff]
      _ ≤ zoomOutCrudeFactor 0 (1 + n) * (2 * eps) := by
            exact hambientCoeffBound
      _ = ((2 : ℝ) ^ 4 * eps) / (2 : ℝ) ^ (2 * (1 + n)) := hfactor

/--
TR18-006 Lemma 3.19 in the rank-one, one-fixed-character case `r = j = 1`.

After fixing the only character, the remaining Fourier sum is over the empty tail, so this is
`fourierCoeff_zoomLevel_one_sq_le_fixedCharacter` written as a restricted sum.
-/
theorem sum_fourierCoeff_zoomLevel_one_fixedCharacter_sq_le
    {n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin (1 + n)) V → ℝ} (hF : BasisInvariant F)
    {eps : ℝ} (hpr : HPseudorandom F 1 eps) (h01 : ∀ x, F x = 0 ∨ F x = 1)
    (A : V) :
    (∑ T : Fin 0 → V,
        (fourierCoeff B (zoomLevel 1 n F) (Fin.cons A T)) ^ 2) ≤
      ((2 : ℝ) ^ 4 * eps) / (2 : ℝ) ^ (2 * (1 + n)) := by
  classical
  let Tzero : Fin 0 → V := fun i => Fin.elim0 i
  have hsubsingleton : Subsingleton (Fin 0 → V) := by
    refine ⟨fun T U => ?_⟩
    funext i
    exact Fin.elim0 i
  have hsum_single (g : (Fin 0 → V) → ℝ) :
      (∑ T : Fin 0 → V, g T) = g Tzero := by
    have := hsubsingleton
    apply Finset.sum_eq_single Tzero
    · intro T _ hT
      exact False.elim (hT (Subsingleton.elim T Tzero))
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ Tzero))
  have hfreq : Fin.cons A Tzero = (fun _ : Fin 1 => A) := by
    funext i
    fin_cases i
    rfl
  rw [hsum_single]
  rw [hfreq]
  exact fourierCoeff_zoomLevel_one_sq_le_fixedCharacter B hB hF hpr h01 A

/--
TR18-006 Lemma 3.19, rank-one square sum.

Summing the fixed-character `r = j = 1` estimate over all characters bounds the full Fourier
square mass of `zoomLevel 1 n F` by `|V|` times the single-character bound.
-/
theorem sum_fourierCoeff_zoomLevel_one_sq_le_card_mul
    {n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin (1 + n)) V → ℝ} (hF : BasisInvariant F)
    {eps : ℝ} (hpr : HPseudorandom F 1 eps) (h01 : ∀ x, F x = 0 ∨ F x = 1) :
    (∑ T : Fin 1 → V, (fourierCoeff B (zoomLevel 1 n F) T) ^ 2) ≤
      (Fintype.card V : ℝ) *
        (((2 : ℝ) ^ 4 * eps) / (2 : ℝ) ^ (2 * (1 + n))) := by
  classical
  let bound : ℝ := ((2 : ℝ) ^ 4 * eps) / (2 : ℝ) ^ (2 * (1 + n))
  have hpoint : ∀ T : Fin 1 → V,
      (fourierCoeff B (zoomLevel 1 n F) T) ^ 2 ≤ bound := by
    intro T
    have hT : T = fun _ : Fin 1 => T 0 := by
      funext i
      fin_cases i
      rfl
    rw [hT]
    exact fourierCoeff_zoomLevel_one_sq_le_fixedCharacter B hB hF hpr h01 (T 0)
  calc
    (∑ T : Fin 1 → V, (fourierCoeff B (zoomLevel 1 n F) T) ^ 2)
        ≤ ∑ _T : Fin 1 → V, bound := by
          apply Finset.sum_le_sum
          intro T _
          exact hpoint T
    _ = (Fintype.card (Fin 1 → V) : ℝ) * bound := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    _ = (Fintype.card V : ℝ) *
        (((2 : ℝ) ^ 4 * eps) / (2 : ℝ) ^ (2 * (1 + n))) := by
          simp [bound]


end Grassmann.Pseudorandom
