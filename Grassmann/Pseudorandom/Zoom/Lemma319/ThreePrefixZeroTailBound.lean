import Grassmann.Pseudorandom.Zoom.Lemma319.J3Estimate

/-!
# Fixed-prefix estimates for Lemma 3.19 at `j = 3, 4, 5`

Steps of the fixed-prefix induction behind Lemma 3.19 of Khot–Minzer–Safra, *Pseudorandom sets in
Grassmann graph have near-perfect expansion* (ECCC TR18-006). Throughout, `F` is basis-invariant,
`0/1`-valued and `H`-pseudorandom with parameter `eps`, and the bounds are squared-coefficient
sums of the form `2^(4m²) eps / 2^(k(m + n))`, the paper's coarse constants.

The zero-tail ambient coefficient bound over three-coordinate fixed-prefix completions follows
from the three-prefix `j = 3` zoom-level estimate. From it come the `j = 4` single-tail and
zoom-level estimates (with an explicit two-term right-hand side, summed over independent
completions, and summed over all completions), the four-prefix `j = 4` zero-tail bound, and the
`j = 5` four-fixed-prefix single-tail estimate.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open scoped BigOperators
open Boolean

universe u


/--
Zero-tail ambient coefficients over three-coordinate fixed-prefix completions
are controlled by the three-prefix `j = 3` zoom-level estimate.
-/
theorem sum_fixedPrefixIndependentCompletions_append_zero_sq_le_threePrefix_j3_paper
    {q n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    {B : Pairing V} (hB : PairingOrthogonal B)
    {A : V} {F : HVertex (Fin ((3 + q) + n)) V → ℝ} (hF : BasisInvariant F)
    {eps : ℝ} (hpr : HPseudorandom F (3 + q) eps)
    (h01 : ∀ x, F x = 0 ∨ F x = 1) (P : Fin 3 → V) :
    let lower : ℝ :=
      ((2 : ℝ) ^ (4 * (3 + q) * (3 + q)) * eps) /
        (2 : ℝ) ^ (((3 + q) + 3) * ((3 + q) + n))
    (∑ T : fixedPrefixIndependentCompletions (q := q) A P,
        (fourierCoeff B F (Fin.append (Fin.append P T.1) (fun _ : Fin n => 0))) ^ 2) ≤
      lower := by
  dsimp only
  exact sum_fixedPrefixIndependentCompletions_append_zero_sq_le_of_prefixZoomLevel
    hB hF P
    (sum_fourierCoeff_zoomLevel_threePrefix_independent_sq_le_j3_paper
      B hB hF hpr h01 P)

/--
The `j = 4` single-tail estimate with three fixed prefix characters `P`, with an explicit
two-term right-hand side: for `A ≠ 0` and `n > 0`, the squared coefficients of `F` at
`Fin.append (Fin.append P T) (Pi.single target A)` sum to at most `zoomOutCrudeFactor (3 + q) n`
times `2^q lower + 2^q 2^3 lower`, where `lower` is the `j = 3` bound.
-/
theorem sum_fourierCoeff_single_tail_fixedPrefix_three_sq_le_j4_components
    {q n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    {B : Pairing V} (hB : PairingOrthogonal B)
    {A : V} (hA : A ≠ 0) {F : HVertex (Fin ((3 + q) + n)) V → ℝ}
    (hF : BasisInvariant F) {eps : ℝ}
    (hpr : HPseudorandom F ((3 + q) + 1) eps)
    (h01 : ∀ x, F x = 0 ∨ F x = 1) (P : Fin 3 → V)
    (target : Fin n) (hn : 0 < n) :
    let lower : ℝ :=
      ((2 : ℝ) ^ (4 * (3 + q) * (3 + q)) * eps) /
        (2 : ℝ) ^ (((3 + q) + 3) * ((3 + q) + n))
    (∑ T : fixedPrefixIndependentCompletions (q := q) A P,
        (fourierCoeff B F (Fin.append (Fin.append P T.1) (Pi.single target A))) ^ 2) ≤
      zoomOutCrudeFactor (3 + q) n *
        (((2 ^ q : ℕ) : ℝ) * lower +
          ((2 ^ q : ℕ) : ℝ) * (((2 ^ 3 : ℕ) : ℝ) * lower)) := by
  classical
  let W : Submodule F2 V := orthogonalSubmodule B A
  let lower : ℝ :=
    ((2 : ℝ) ^ (4 * (3 + q) * (3 + q)) * eps) /
      (2 : ℝ) ^ (((3 + q) + 3) * ((3 + q) + n))
  let restrictedZoomSum : ℝ :=
    ∑ S : prefixIndependentCompletions (q := q) (submoduleFrequencyTuple B W P),
      (fourierCoeff (selfDualPairing W)
        (zoomLevel (3 + q) n (submoduleTupleRestriction F W))
        (Fin.append (submoduleFrequencyTuple B W P) S.1)) ^ 2
  let shiftedAvoidingSum : ℝ :=
    ∑ b : Fin 3 → F2,
      ∑ T : fixedPrefixIndependentCompletions (q := q) A
          (orthogonalToggleFrequency A P b),
        (fourierCoeff B F
          (Fin.append (Fin.append (orthogonalToggleFrequency A P b) T.1)
            (fun _ : Fin n => 0))) ^ 2
  have hbase :=
    sum_fixedPrefixIndependentCompletions_single_tail_sq_le_crude_induction
      (p := 3) (q := q) (n := n) (A := A) hB hA hF P target hn
  have hGW : BasisInvariant (submoduleTupleRestriction F W) := by
    dsimp [W]
    exact submoduleTupleRestriction_basisInvariant hF (orthogonalSubmodule B A)
  have hprW : HPseudorandom (submoduleTupleRestriction F W) (3 + q) eps := by
    dsimp [W]
    exact HPseudorandom.orthogonalRestriction_succ hB hA hpr
  have h01W : ∀ x : HVertex (Fin ((3 + q) + n)) W,
      submoduleTupleRestriction F W x = 0 ∨ submoduleTupleRestriction F W x = 1 := by
    intro x
    exact h01 (fun i => ((x i : W) : V))
  have hrestricted : restrictedZoomSum ≤ lower := by
    dsimp [restrictedZoomSum, lower, W]
    exact sum_fourierCoeff_zoomLevel_threePrefix_independent_sq_le_j3_paper
      (selfDualPairing (orthogonalSubmodule B A))
      (selfDualPairing_orthogonal (orthogonalSubmodule B A))
      hGW hprW h01W
      (submoduleFrequencyTuple B (orthogonalSubmodule B A) P)
  have hprLower : HPseudorandom F (3 + q) eps := hpr.mono_rank (by omega)
  have hshifted_each : ∀ b : Fin 3 → F2,
      (∑ T : fixedPrefixIndependentCompletions (q := q) A
          (orthogonalToggleFrequency A P b),
        (fourierCoeff B F
          (Fin.append (Fin.append (orthogonalToggleFrequency A P b) T.1)
            (fun _ : Fin n => 0))) ^ 2) ≤ lower := by
    intro b
    dsimp [lower]
    exact sum_fixedPrefixIndependentCompletions_append_zero_sq_le_threePrefix_j3_paper
      hB hF hprLower h01 (orthogonalToggleFrequency A P b)
  have hshifted : shiftedAvoidingSum ≤ ((2 ^ 3 : ℕ) : ℝ) * lower := by
    calc
      shiftedAvoidingSum
          ≤ ∑ _b : Fin 3 → F2, lower := by
            dsimp [shiftedAvoidingSum]
            exact Finset.sum_le_sum fun b _ => hshifted_each b
      _ = ((Fintype.card (Fin 3 → F2) : ℝ) * lower) := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      _ = ((2 ^ 3 : ℕ) : ℝ) * lower := by
            rw [card_fin_fun_f2]
  have hinner :
      ((2 ^ q : ℕ) : ℝ) * restrictedZoomSum +
          ((2 ^ q : ℕ) : ℝ) * shiftedAvoidingSum ≤
        ((2 ^ q : ℕ) : ℝ) * lower +
          ((2 ^ q : ℕ) : ℝ) * (((2 ^ 3 : ℕ) : ℝ) * lower) := by
    exact add_le_add
      (mul_le_mul_of_nonneg_left hrestricted (by positivity))
      (mul_le_mul_of_nonneg_left hshifted (by positivity))
  dsimp only
  calc
    (∑ T : fixedPrefixIndependentCompletions (q := q) A P,
        (fourierCoeff B F (Fin.append (Fin.append P T.1) (Pi.single target A))) ^ 2)
        ≤ zoomOutCrudeFactor (3 + q) n *
          (((2 ^ q : ℕ) : ℝ) * restrictedZoomSum +
            ((2 ^ q : ℕ) : ℝ) * shiftedAvoidingSum) := by
          exact hbase
    _ ≤ zoomOutCrudeFactor (3 + q) n *
        (((2 ^ q : ℕ) : ℝ) * lower +
          ((2 ^ q : ℕ) : ℝ) * (((2 ^ 3 : ℕ) : ℝ) * lower)) := by
          exact mul_le_mul_of_nonneg_left hinner (zoomOutCrudeFactor_nonneg (3 + q) n)

/-- The `j = 4` single-tail estimate with three fixed prefix characters, with the paper's coarse
constant `2^(4(q+4)²) eps / 2^((q+8)(q+3+n))`. -/
theorem sum_fourierCoeff_single_tail_fixedPrefix_three_sq_le_j4_paper
    {q n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    {B : Pairing V} (hB : PairingOrthogonal B)
    {A : V} (hA : A ≠ 0) {F : HVertex (Fin ((3 + q) + n)) V → ℝ}
    (hF : BasisInvariant F) {eps : ℝ}
    (hpr : HPseudorandom F ((3 + q) + 1) eps)
    (h01 : ∀ x, F x = 0 ∨ F x = 1) (P : Fin 3 → V)
    (target : Fin n) (hn : 0 < n) :
    (∑ T : fixedPrefixIndependentCompletions (q := q) A P,
        (fourierCoeff B F (Fin.append (Fin.append P T.1) (Pi.single target A))) ^ 2) ≤
      (((2 : ℝ) ^ (4 * ((3 + q) + 1) * ((3 + q) + 1)) * eps) /
        (2 : ℝ) ^ (((3 + q) + 3 + 2) * ((3 + q) + n))) := by
  have heps_nonneg : 0 ≤ eps := by
    have havg_nonneg : 0 ≤ Probability.avg F := by
      apply Probability.avg_nonneg
      intro x
      rcases h01 x with hx | hx <;> simp [hx]
    exact havg_nonneg.trans hpr.avg_le_eps
  exact (sum_fourierCoeff_single_tail_fixedPrefix_three_sq_le_j4_components
    hB hA hF hpr h01 P target hn).trans
      (zoomOutCrudeFactor_fixedPrefix_components_le_paper 3 q n heps_nonneg)

/--
The `j = 4` estimate for zoom-level coefficients: for `A ≠ 0`, the squared coefficients of
`zoomLevel (q + 4) n F` at `Fin.cons A (Fin.append P T)`, summed over completions `T`
with `(A, P, T)` linearly independent, are at most `2^(4(q+4)²) eps / 2^((q+8)(q+4+n))`.
-/
theorem sum_fourierCoeff_zoomLevel_four_fixedCharacters_independent_sq_le_j4_paper
    {q n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {A : V} (hA : A ≠ 0) (P : Fin 3 → V)
    {F : HVertex (Fin (((3 + q) + 1) + n)) V → ℝ} (hF : BasisInvariant F)
    {eps : ℝ} (hpr : HPseudorandom F ((3 + q) + 1) eps)
    (h01 : ∀ x, F x = 0 ∨ F x = 1) :
    (∑ T : fixedPrefixIndependentCompletions (q := q) A P,
        (fourierCoeff B (zoomLevel ((3 + q) + 1) n F)
          (Fin.cons A (Fin.append P T.1))) ^ 2) ≤
      (((2 : ℝ) ^ (4 * ((3 + q) + 1) * ((3 + q) + 1)) * eps) /
        (2 : ℝ) ^ (((3 + q) + 3 + 2) * (((3 + q) + 1) + n))) := by
  classical
  let hlen : (3 + q) + (1 + n) = ((3 + q) + 1) + n := by omega
  let F0 : HVertex (Fin ((3 + q) + (1 + n))) V → ℝ := recastTupleFunction hlen F
  let target : Fin (1 + n) := ⟨0, by omega⟩
  have hF0 : BasisInvariant F0 := by
    dsimp [F0]
    exact recastTupleFunction_basisInvariant hlen hF
  have hpr0 : HPseudorandom F0 ((3 + q) + 1) eps := by
    dsimp [F0]
    exact HPseudorandom.recastTupleFunction hlen hpr
  have h010 : ∀ x : HVertex (Fin ((3 + q) + (1 + n))) V, F0 x = 0 ∨ F0 x = 1 := by
    intro x
    dsimp [F0]
    exact h01 (finTupleCast hlen x)
  have hsingle :=
    sum_fourierCoeff_single_tail_fixedPrefix_three_sq_le_j4_paper
      (q := q) (n := 1 + n) hB hA hF0 hpr0 h010 P target (by omega)
  have hcoeff (T : fixedPrefixIndependentCompletions (q := q) A P) :
      fourierCoeff B (zoomLevel ((3 + q) + 1) n F)
          (Fin.cons A (Fin.append P T.1)) =
        fourierCoeff B F0 (Fin.append (Fin.append P T.1) (Pi.single target A)) := by
    have hzoom :
        fourierCoeff B (zoomLevel ((3 + q) + 1) n F)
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
      fourierCoeff B (zoomLevel ((3 + q) + 1) n F)
          (Fin.cons A (Fin.append P T.1))
          = fourierCoeff B F
              (Fin.append (Fin.cons A (Fin.append P T.1)) (fun _ : Fin n => 0)) := hzoom
      _ = fourierCoeff B F
            (finTupleCast hlen (Fin.append (Fin.append P T.1) (Pi.single target A))) := hsame
      _ = fourierCoeff B F0 (Fin.append (Fin.append P T.1) (Pi.single target A)) :=
            hrecast.symm
  have hsum_eq :
      (∑ T : fixedPrefixIndependentCompletions (q := q) A P,
          (fourierCoeff B (zoomLevel ((3 + q) + 1) n F)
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
        ≤ (((2 : ℝ) ^ (4 * ((3 + q) + 1) * ((3 + q) + 1)) * eps) /
            (2 : ℝ) ^ (((3 + q) + 3 + 2) * ((3 + q) + (1 + n)))) := hsingle
    _ = (((2 : ℝ) ^ (4 * ((3 + q) + 1) * ((3 + q) + 1)) * eps) /
        (2 : ℝ) ^ (((3 + q) + 3 + 2) * (((3 + q) + 1) + n))) := by
          rw [show (3 + q) + (1 + n) = ((3 + q) + 1) + n by omega]

/-- The `j = 4` zoom-level estimate of
`sum_fourierCoeff_zoomLevel_four_fixedCharacters_independent_sq_le_j4_paper`, summed over all
completions `T : Fin q → V` and for any `A`; the dependent completions contribute zero. -/
theorem sum_fourierCoeff_zoomLevel_four_fixedCharacters_sq_le_j4_paper
    {q n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (A : V) (P : Fin 3 → V)
    {F : HVertex (Fin (((3 + q) + 1) + n)) V → ℝ} (hF : BasisInvariant F)
    {eps : ℝ} (hpr : HPseudorandom F ((3 + q) + 1) eps)
    (h01 : ∀ x, F x = 0 ∨ F x = 1) :
    (∑ T : Fin q → V,
        (fourierCoeff B (zoomLevel ((3 + q) + 1) n F)
          (Fin.cons A (Fin.append P T))) ^ 2) ≤
      (((2 : ℝ) ^ (4 * ((3 + q) + 1) * ((3 + q) + 1)) * eps) /
        (2 : ℝ) ^ (((3 + q) + 3 + 2) * (((3 + q) + 1) + n))) := by
  classical
  have heps_nonneg : 0 ≤ eps := by
    have havg_nonneg : 0 ≤ Probability.avg F := by
      apply Probability.avg_nonneg
      intro x
      rcases h01 x with hx | hx <;> simp [hx]
    exact havg_nonneg.trans hpr.avg_le_eps
  have hrhs_nonneg :
      0 ≤ (((2 : ℝ) ^ (4 * ((3 + q) + 1) * ((3 + q) + 1)) * eps) /
        (2 : ℝ) ^ (((3 + q) + 3 + 2) * (((3 + q) + 1) + n))) := by
    exact div_nonneg (mul_nonneg (by positivity) heps_nonneg) (by positivity)
  by_cases hA : A = 0
  · have hsum_zero :
        (∑ T : Fin q → V,
            (fourierCoeff B (zoomLevel ((3 + q) + 1) n F)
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
    exact sum_fourierCoeff_zoomLevel_four_fixedCharacters_independent_sq_le_j4_paper
      B hB hA P hF hpr h01

/--
The `j = 4` zoom-level estimate with a four-character fixed prefix `P`: the squared coefficients
of `zoomLevel (4 + q) n F` at `Fin.append P T`, over independent completions `T`, are at most
`2^(4(4+q)²) eps / 2^((8+q)(4+q+n))`.

This is the lower-rank input of the `j = 5` step.
-/
theorem sum_fourierCoeff_zoomLevel_fourPrefix_independent_sq_le_j4_paper
    {q n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin ((4 + q) + n)) V → ℝ} (hF : BasisInvariant F)
    {eps : ℝ} (hpr : HPseudorandom F (4 + q) eps)
    (h01 : ∀ x, F x = 0 ∨ F x = 1) (P : Fin 4 → V) :
    let lower : ℝ :=
      ((2 : ℝ) ^ (4 * (4 + q) * (4 + q)) * eps) /
        (2 : ℝ) ^ (((4 + q) + 4) * ((4 + q) + n))
    (∑ T : prefixIndependentCompletions (q := q) P,
        (fourierCoeff B (zoomLevel (4 + q) n F) (Fin.append P T.1)) ^ 2) ≤
      lower := by
  classical
  let lower : ℝ :=
    ((2 : ℝ) ^ (4 * (4 + q) * (4 + q)) * eps) /
      (2 : ℝ) ^ (((4 + q) + 4) * ((4 + q) + n))
  let Ptail : Fin 3 → V := fun i => P i.succ
  let hlen : (((3 + q) + 1) + n) = (4 + q) + n := by omega
  let F0 : HVertex (Fin (((3 + q) + 1) + n)) V → ℝ := recastTupleFunction hlen F
  let coeff : (Fin q → V) → ℝ := fun T =>
    (fourierCoeff B (zoomLevel ((3 + q) + 1) n F0)
      (Fin.cons (P 0) (Fin.append Ptail T))) ^ 2
  have hF0 : BasisInvariant F0 := by
    dsimp [F0]
    exact recastTupleFunction_basisInvariant hlen hF
  have hpr0 : HPseudorandom F0 ((3 + q) + 1) eps := by
    dsimp [F0]
    exact HPseudorandom.recastTupleFunction hlen (hpr.mono_rank (by omega))
  have h010 : ∀ x : HVertex (Fin (((3 + q) + 1) + n)) V, F0 x = 0 ∨ F0 x = 1 := by
    intro x
    dsimp [F0]
    exact h01 (finTupleCast hlen x)
  have hfull :
      (∑ T : Fin q → V, coeff T) ≤ lower := by
    dsimp [coeff, lower, F0, Ptail]
    have hbound :=
      sum_fourierCoeff_zoomLevel_four_fixedCharacters_sq_le_j4_paper
        (q := q) (n := n) B hB (P 0) (fun i : Fin 3 => P i.succ) hF0 hpr0 h010
    rw [show 4 * ((3 + q) + 1) * ((3 + q) + 1) =
        4 * (4 + q) * (4 + q) by ring] at hbound
    rw [show (((3 + q) + 3 + 2) * (((3 + q) + 1) + n)) =
        ((4 + q) + 4) * ((4 + q) + n) by ring] at hbound
    exact hbound
  have hsum_eq :
      (∑ T : prefixIndependentCompletions (q := q) P,
          (fourierCoeff B (zoomLevel (4 + q) n F) (Fin.append P T.1)) ^ 2) =
        ∑ T : prefixIndependentCompletions (q := q) P, coeff T.1 := by
    apply Finset.sum_congr rfl
    intro T _
    dsimp [coeff, F0, Ptail]
    rw [fourierCoeff_zoomLevel_append_succPrefix_eq_cons_recast
      (p := 3) (q := q) (n := n) B F P T.1]
  have hsub :
      (∑ T : prefixIndependentCompletions (q := q) P, coeff T.1) ≤
        ∑ T : Fin q → V, coeff T :=
    sum_prefixIndependentCompletions_le_sum_of_nonneg P coeff (fun T => sq_nonneg _)
  dsimp only
  rw [hsum_eq]
  exact hsub.trans hfull

/--
Zero-tail ambient coefficients over four-coordinate fixed-prefix completions
are controlled by the four-prefix `j = 4` zoom-level estimate.
-/
theorem sum_fixedPrefixIndependentCompletions_append_zero_sq_le_fourPrefix_j4_paper
    {q n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    {B : Pairing V} (hB : PairingOrthogonal B)
    {A : V} {F : HVertex (Fin ((4 + q) + n)) V → ℝ} (hF : BasisInvariant F)
    {eps : ℝ} (hpr : HPseudorandom F (4 + q) eps)
    (h01 : ∀ x, F x = 0 ∨ F x = 1) (P : Fin 4 → V) :
    let lower : ℝ :=
      ((2 : ℝ) ^ (4 * (4 + q) * (4 + q)) * eps) /
        (2 : ℝ) ^ (((4 + q) + 4) * ((4 + q) + n))
    (∑ T : fixedPrefixIndependentCompletions (q := q) A P,
        (fourierCoeff B F (Fin.append (Fin.append P T.1) (fun _ : Fin n => 0))) ^ 2) ≤
      lower := by
  dsimp only
  exact sum_fixedPrefixIndependentCompletions_append_zero_sq_le_of_prefixZoomLevel
    hB hF P
    (sum_fourierCoeff_zoomLevel_fourPrefix_independent_sq_le_j4_paper
      B hB hF hpr h01 P)

/--
The `j = 5` four-fixed-prefix ambient single-tail estimate, in component form.
-/
theorem sum_fourierCoeff_single_tail_fixedPrefix_four_sq_le_j5_components
    {q n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    {B : Pairing V} (hB : PairingOrthogonal B)
    {A : V} (hA : A ≠ 0) {F : HVertex (Fin ((4 + q) + n)) V → ℝ}
    (hF : BasisInvariant F) {eps : ℝ}
    (hpr : HPseudorandom F ((4 + q) + 1) eps)
    (h01 : ∀ x, F x = 0 ∨ F x = 1) (P : Fin 4 → V)
    (target : Fin n) (hn : 0 < n) :
    let lower : ℝ :=
      ((2 : ℝ) ^ (4 * (4 + q) * (4 + q)) * eps) /
        (2 : ℝ) ^ (((4 + q) + 4) * ((4 + q) + n))
    (∑ T : fixedPrefixIndependentCompletions (q := q) A P,
        (fourierCoeff B F (Fin.append (Fin.append P T.1) (Pi.single target A))) ^ 2) ≤
      zoomOutCrudeFactor (4 + q) n *
        (((2 ^ q : ℕ) : ℝ) * lower +
          ((2 ^ q : ℕ) : ℝ) * (((2 ^ 4 : ℕ) : ℝ) * lower)) := by
  classical
  let W : Submodule F2 V := orthogonalSubmodule B A
  let lower : ℝ :=
    ((2 : ℝ) ^ (4 * (4 + q) * (4 + q)) * eps) /
      (2 : ℝ) ^ (((4 + q) + 4) * ((4 + q) + n))
  let restrictedZoomSum : ℝ :=
    ∑ S : prefixIndependentCompletions (q := q) (submoduleFrequencyTuple B W P),
      (fourierCoeff (selfDualPairing W)
        (zoomLevel (4 + q) n (submoduleTupleRestriction F W))
        (Fin.append (submoduleFrequencyTuple B W P) S.1)) ^ 2
  let shiftedAvoidingSum : ℝ :=
    ∑ b : Fin 4 → F2,
      ∑ T : fixedPrefixIndependentCompletions (q := q) A
          (orthogonalToggleFrequency A P b),
        (fourierCoeff B F
          (Fin.append (Fin.append (orthogonalToggleFrequency A P b) T.1)
            (fun _ : Fin n => 0))) ^ 2
  have hbase :=
    sum_fixedPrefixIndependentCompletions_single_tail_sq_le_crude_induction
      (p := 4) (q := q) (n := n) (A := A) hB hA hF P target hn
  have hGW : BasisInvariant (submoduleTupleRestriction F W) := by
    dsimp [W]
    exact submoduleTupleRestriction_basisInvariant hF (orthogonalSubmodule B A)
  have hprW : HPseudorandom (submoduleTupleRestriction F W) (4 + q) eps := by
    dsimp [W]
    exact HPseudorandom.orthogonalRestriction_succ hB hA hpr
  have h01W : ∀ x : HVertex (Fin ((4 + q) + n)) W,
      submoduleTupleRestriction F W x = 0 ∨ submoduleTupleRestriction F W x = 1 := by
    intro x
    exact h01 (fun i => ((x i : W) : V))
  have hrestricted : restrictedZoomSum ≤ lower := by
    dsimp [restrictedZoomSum, lower, W]
    exact sum_fourierCoeff_zoomLevel_fourPrefix_independent_sq_le_j4_paper
      (selfDualPairing (orthogonalSubmodule B A))
      (selfDualPairing_orthogonal (orthogonalSubmodule B A))
      hGW hprW h01W
      (submoduleFrequencyTuple B (orthogonalSubmodule B A) P)
  have hprLower : HPseudorandom F (4 + q) eps := hpr.mono_rank (by omega)
  have hshifted_each : ∀ b : Fin 4 → F2,
      (∑ T : fixedPrefixIndependentCompletions (q := q) A
          (orthogonalToggleFrequency A P b),
        (fourierCoeff B F
          (Fin.append (Fin.append (orthogonalToggleFrequency A P b) T.1)
            (fun _ : Fin n => 0))) ^ 2) ≤ lower := by
    intro b
    dsimp [lower]
    exact sum_fixedPrefixIndependentCompletions_append_zero_sq_le_fourPrefix_j4_paper
      hB hF hprLower h01 (orthogonalToggleFrequency A P b)
  have hshifted : shiftedAvoidingSum ≤ ((2 ^ 4 : ℕ) : ℝ) * lower := by
    calc
      shiftedAvoidingSum
          ≤ ∑ _b : Fin 4 → F2, lower := by
            dsimp [shiftedAvoidingSum]
            exact Finset.sum_le_sum fun b _ => hshifted_each b
      _ = ((Fintype.card (Fin 4 → F2) : ℝ) * lower) := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      _ = ((2 ^ 4 : ℕ) : ℝ) * lower := by
            rw [card_fin_fun_f2]
  have hinner :
      ((2 ^ q : ℕ) : ℝ) * restrictedZoomSum +
          ((2 ^ q : ℕ) : ℝ) * shiftedAvoidingSum ≤
        ((2 ^ q : ℕ) : ℝ) * lower +
          ((2 ^ q : ℕ) : ℝ) * (((2 ^ 4 : ℕ) : ℝ) * lower) := by
    exact add_le_add
      (mul_le_mul_of_nonneg_left hrestricted (by positivity))
      (mul_le_mul_of_nonneg_left hshifted (by positivity))
  dsimp only
  calc
    (∑ T : fixedPrefixIndependentCompletions (q := q) A P,
        (fourierCoeff B F (Fin.append (Fin.append P T.1) (Pi.single target A))) ^ 2)
        ≤ zoomOutCrudeFactor (4 + q) n *
          (((2 ^ q : ℕ) : ℝ) * restrictedZoomSum +
            ((2 ^ q : ℕ) : ℝ) * shiftedAvoidingSum) := by
          exact hbase
    _ ≤ zoomOutCrudeFactor (4 + q) n *
        (((2 ^ q : ℕ) : ℝ) * lower +
          ((2 ^ q : ℕ) : ℝ) * (((2 ^ 4 : ℕ) : ℝ) * lower)) := by
          exact mul_le_mul_of_nonneg_left hinner (zoomOutCrudeFactor_nonneg (4 + q) n)

end Grassmann.Pseudorandom
