import Grassmann.Pseudorandom.Zoom.Lemma319.J5Estimate

/-!
# TR18-006 Lemma 3.19: the fixed-prefix Fourier-mass bound

The modules `Grassmann.Pseudorandom.Zoom.Lemma319.*` prove the `j = 0` Fourier-mass estimate
of TR18-006 Lemma 3.19 and the `j = 1` case.  This file proves the lemma in the paper's generic
fixed-prefix form by a uniform induction on the prefix length, so every
positive-`j` slice is obtained at once.

The recurrence is `lemma319_prefixIndependentMass_succ_le_paper`
(the induction step over the number of fixed characters), with base case
`sum_all_fourierCoeff_zoomLevel_sq_le_paper_mul_eps` and `j = 1` case
`sum_fourierCoeff_zoomLevel_succ_fixedCharacter_sq_le_j1_paper`,
and the single-tail step driven by
`sum_fixedPrefixIndependentCompletions_single_tail_sq_le_crude_induction` plus
`zoomOutCrudeFactor_fixedPrefix_components_le_paper`.  The final statement is
`lemma319_fixedPrefixMass_le_paper`.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open scoped BigOperators
open Boolean

universe u

/-- The paper's coarse right-hand side `2^(4r²) · ε / 2^((r + j)(r + n))` in TR18-006
Lemma 3.19, with ambient length `ℓ = r + n`. -/
def lemma319PaperBound (r j n : ℕ) (eps : ℝ) : ℝ :=
  (((2 : ℝ) ^ (4 * r * r) * eps) / (2 : ℝ) ^ ((r + j) * (r + n)))

/--
The fixed-prefix Fourier mass in TR18-006 Lemma 3.19, expressed in the
`zoomLevel r n` parametrization where the paper ambient length is `ell = r + n`.

The fixed characters are the prefix `P : Fin j → V`; the sum ranges over the
remaining `r - j` characters.  The cast turns the appended `j + (r - j)` tuple
into the `Fin r` frequency tuple expected by `fourierCoeff`.
-/
def lemma319FixedPrefixMass {j r n : ℕ} (hjr : j ≤ r) {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (F : HVertex (Fin (r + n)) V → ℝ) (P : Fin j → V) : ℝ :=
  ∑ T : Fin (r - j) → V,
    (fourierCoeff B (zoomLevel r n F)
      (finTupleCast (by omega : j + (r - j) = r) (Fin.append P T))) ^ 2

/-- The prefix mass over independent completions used in the fixed-prefix induction: the sum
of the squared Fourier coefficients of `zoomLevel (p + q) n F` at `P ++ T`, over the tails
`T` in `prefixIndependentCompletions P`. -/
def lemma319PrefixIndependentMass {p q n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (F : HVertex (Fin ((p + q) + n)) V → ℝ) (P : Fin p → V) :
    ℝ :=
  ∑ T : prefixIndependentCompletions (q := q) P,
    (fourierCoeff B (zoomLevel (p + q) n F) (Fin.append P T.1)) ^ 2

/-- The ambient single-tail bound `2^(4(p+q+1)²) · ε / 2^((2p+q+2)(p+q+n))` appearing inside
the positive-`j` recurrence. -/
def lemma319SingleTailBound (p q n : ℕ) (eps : ℝ) : ℝ :=
  (((2 : ℝ) ^ (4 * ((p + q) + 1) * ((p + q) + 1)) * eps) /
    (2 : ℝ) ^ (((p + q) + p + 2) * ((p + q) + n)))

/-- Casting a cons tuple across the empty-prefix append convention. -/
theorem finTupleCast_cons_eq_cons_append_emptyPrefix {q : ℕ} {V : Type u}
    (P : Fin 0 → V) (A : V) (T : Fin q → V) :
    finTupleCast (by omega : q + 1 = (0 + q) + 1) (Fin.cons A T) =
      Fin.cons A (Fin.append P T) := by
  have hP : P = fun i => Fin.elim0 i := by
    funext i
    exact Fin.elim0 i
  subst P
  ext k
  refine Fin.cases ?_ ?_ k
  · simp [finTupleCast]
  · intro k
    refine Fin.addCases (m := 0) (n := q) (fun i => ?_) (fun j => ?_) k
    · exact Fin.elim0 i
    · simp [finTupleCast, Fin.append, Fin.natAdd, Fin.cons]
      have hidxCast : (Fin.cast (by omega : q = 0 + q) j : Fin (0 + q)) =
          Fin.natAdd 0 j := by
        ext
        simp [Fin.natAdd]
      have hrightCast :
          Fin.addCases (fun i : Fin 0 => Fin.elim0 i) T
              (Fin.cast (by omega : q = 0 + q) j : Fin (0 + q)) = T j := by
        exact (congrArg (Fin.addCases (fun i : Fin 0 => Fin.elim0 i) T) hidxCast).trans
          (Fin.addCases_right (m := 0) (n := q)
            (motive := fun _ => V)
            (left := fun i : Fin 0 => Fin.elim0 i) (right := T) j)
      exact hrightCast.symm

/-- Casting an empty-prefix append is the original tuple. -/
theorem finTupleCast_append_emptyPrefix {q : ℕ} {V : Type u}
    (P : Fin 0 → V) (T : Fin q → V) :
    finTupleCast (by omega : 0 + q = q) (Fin.append P T) = T := by
  have hP : P = fun i => Fin.elim0 i := by
    funext i
    exact Fin.elim0 i
  subst P
  ext k
  simp [finTupleCast, Fin.append]
  have hrightCast :
      Fin.addCases (fun i : Fin 0 => Fin.elim0 i) T
          (Fin.cast (by omega : q = 0 + q) k : Fin (0 + q)) = T k := by
    have hidxCast : (Fin.cast (by omega : q = 0 + q) k : Fin (0 + q)) =
        Fin.natAdd 0 k := by
      ext
      simp [Fin.natAdd]
    exact (congrArg (Fin.addCases (fun i : Fin 0 => Fin.elim0 i) T) hidxCast).trans
      (Fin.addCases_right (m := 0) (n := q)
        (motive := fun _ => V)
        (left := fun i : Fin 0 => Fin.elim0 i) (right := T) k)
  exact hrightCast

/--
Generic positive fixed-prefix single-tail step for TR18-006 Lemma 3.19.

This is the component calculation of the single-tail step, uniform in the prefix length.
The hypothesis `hprefix` is exactly the induction
hypothesis at prefix length `p`, used once for the restricted hyperplane term
and once for each shifted avoiding prefix.
-/
theorem lemma319_singleTail_fixedPrefix_sq_le_of_prefix
    {p q n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    {B : Pairing V} (hB : PairingOrthogonal B)
    {A : V} (hA : A ≠ 0) {F : HVertex (Fin ((p + q) + n)) V → ℝ}
    (hF : BasisInvariant F) {eps : ℝ}
    (hpr : HPseudorandom F ((p + q) + 1) eps)
    (h01 : ∀ x, F x = 0 ∨ F x = 1) (P : Fin p → V)
    (target : Fin n) (hn : 0 < n)
    (hprefix :
      ∀ {W : Type u} [Fintype W] [DecidableEq W] [AddCommGroup W] [Module F2 W]
        [FiniteDimensional F2 W],
        (B' : Pairing W) → PairingOrthogonal B' →
        {G : HVertex (Fin ((p + q) + n)) W → ℝ} → BasisInvariant G →
        HPseudorandom G (p + q) eps → (∀ x, G x = 0 ∨ G x = 1) →
        (P' : Fin p → W) →
        lemma319PrefixIndependentMass B' G P' ≤ lemma319PaperBound (p + q) p n eps) :
    (∑ T : fixedPrefixIndependentCompletions (q := q) A P,
        (fourierCoeff B F (Fin.append (Fin.append P T.1) (Pi.single target A))) ^ 2) ≤
      lemma319SingleTailBound p q n eps := by
  classical
  let W : Submodule F2 V := orthogonalSubmodule B A
  let lower : ℝ := lemma319PaperBound (p + q) p n eps
  let restrictedZoomSum : ℝ :=
    ∑ S : prefixIndependentCompletions (q := q) (submoduleFrequencyTuple B W P),
      (fourierCoeff (selfDualPairing W)
        (zoomLevel (p + q) n (submoduleTupleRestriction F W))
        (Fin.append (submoduleFrequencyTuple B W P) S.1)) ^ 2
  let shiftedAvoidingSum : ℝ :=
    ∑ b : Fin p → F2,
      ∑ T : fixedPrefixIndependentCompletions (q := q) A
          (orthogonalToggleFrequency A P b),
        (fourierCoeff B F
          (Fin.append (Fin.append (orthogonalToggleFrequency A P b) T.1)
            (fun _ : Fin n => 0))) ^ 2
  have hbase :=
    sum_fixedPrefixIndependentCompletions_single_tail_sq_le_crude_induction
      (p := p) (q := q) (n := n) (A := A) hB hA hF P target hn
  have hGW : BasisInvariant (submoduleTupleRestriction F W) := by
    dsimp [W]
    exact submoduleTupleRestriction_basisInvariant hF (orthogonalSubmodule B A)
  have hprW : HPseudorandom (submoduleTupleRestriction F W) (p + q) eps := by
    dsimp [W]
    exact HPseudorandom.orthogonalRestriction_succ hB hA hpr
  have h01W : ∀ x : HVertex (Fin ((p + q) + n)) W,
      submoduleTupleRestriction F W x = 0 ∨ submoduleTupleRestriction F W x = 1 := by
    intro x
    exact h01 (fun i => ((x i : W) : V))
  have hrestricted : restrictedZoomSum ≤ lower := by
    dsimp [restrictedZoomSum, lower, W]
    exact hprefix
      (selfDualPairing (orthogonalSubmodule B A))
      (selfDualPairing_orthogonal (orthogonalSubmodule B A))
      hGW hprW h01W
      (submoduleFrequencyTuple B (orthogonalSubmodule B A) P)
  have hprLower : HPseudorandom F (p + q) eps := hpr.mono_rank (by omega)
  have hshifted_each : ∀ b : Fin p → F2,
      (∑ T : fixedPrefixIndependentCompletions (q := q) A
          (orthogonalToggleFrequency A P b),
        (fourierCoeff B F
          (Fin.append (Fin.append (orthogonalToggleFrequency A P b) T.1)
            (fun _ : Fin n => 0))) ^ 2) ≤ lower := by
    intro b
    dsimp [lower]
    exact sum_fixedPrefixIndependentCompletions_append_zero_sq_le_of_prefixZoomLevel
      hB hF (orthogonalToggleFrequency A P b)
      (hprefix B hB hF hprLower h01 (orthogonalToggleFrequency A P b))
  have hshifted : shiftedAvoidingSum ≤ ((2 ^ p : ℕ) : ℝ) * lower := by
    calc
      shiftedAvoidingSum
          ≤ ∑ _b : Fin p → F2, lower := by
            dsimp [shiftedAvoidingSum]
            exact Finset.sum_le_sum fun b _ => hshifted_each b
      _ = ((Fintype.card (Fin p → F2) : ℝ) * lower) := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      _ = ((2 ^ p : ℕ) : ℝ) * lower := by
            rw [card_fin_fun_f2]
  have hinner :
      ((2 ^ q : ℕ) : ℝ) * restrictedZoomSum +
          ((2 ^ q : ℕ) : ℝ) * shiftedAvoidingSum ≤
        ((2 ^ q : ℕ) : ℝ) * lower +
          ((2 ^ q : ℕ) : ℝ) * (((2 ^ p : ℕ) : ℝ) * lower) := by
    exact add_le_add
      (mul_le_mul_of_nonneg_left hrestricted (by positivity))
      (mul_le_mul_of_nonneg_left hshifted (by positivity))
  have heps_nonneg : 0 ≤ eps := by
    have havg_nonneg : 0 ≤ Probability.avg F := by
      apply Probability.avg_nonneg
      intro x
      rcases h01 x with hx | hx <;> simp [hx]
    exact havg_nonneg.trans hpr.avg_le_eps
  dsimp [lemma319SingleTailBound]
  calc
    (∑ T : fixedPrefixIndependentCompletions (q := q) A P,
        (fourierCoeff B F (Fin.append (Fin.append P T.1) (Pi.single target A))) ^ 2)
        ≤ zoomOutCrudeFactor (p + q) n *
          (((2 ^ q : ℕ) : ℝ) * restrictedZoomSum +
            ((2 ^ q : ℕ) : ℝ) * shiftedAvoidingSum) := by
          exact hbase
    _ ≤ zoomOutCrudeFactor (p + q) n *
        (((2 ^ q : ℕ) : ℝ) * lower +
          ((2 ^ q : ℕ) : ℝ) * (((2 ^ p : ℕ) : ℝ) * lower)) := by
          exact mul_le_mul_of_nonneg_left hinner (zoomOutCrudeFactor_nonneg (p + q) n)
    _ ≤ (((2 : ℝ) ^ (4 * ((p + q) + 1) * ((p + q) + 1)) * eps) /
        (2 : ℝ) ^ (((p + q) + p + 2) * ((p + q) + n))) := by
          dsimp [lower, lemma319PaperBound]
          exact zoomOutCrudeFactor_fixedPrefix_components_le_paper p q n heps_nonneg

/--
Generic positive fixed-prefix estimate for zoom-level Fourier coefficients,
restricted to independent completions.
-/
theorem lemma319_fixedCharacters_independent_sq_le_of_prefix
    {p q n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {A : V} (hA : A ≠ 0) (P : Fin p → V)
    {F : HVertex (Fin (((p + q) + 1) + n)) V → ℝ} (hF : BasisInvariant F)
    {eps : ℝ} (hpr : HPseudorandom F ((p + q) + 1) eps)
    (h01 : ∀ x, F x = 0 ∨ F x = 1)
    (hprefix :
      ∀ {W : Type u} [Fintype W] [DecidableEq W] [AddCommGroup W] [Module F2 W]
        [FiniteDimensional F2 W],
        (B' : Pairing W) → PairingOrthogonal B' →
        {G : HVertex (Fin ((p + q) + (1 + n))) W → ℝ} → BasisInvariant G →
        HPseudorandom G (p + q) eps → (∀ x, G x = 0 ∨ G x = 1) →
        (P' : Fin p → W) →
        lemma319PrefixIndependentMass B' G P' ≤
          lemma319PaperBound (p + q) p (1 + n) eps) :
    (∑ T : fixedPrefixIndependentCompletions (q := q) A P,
        (fourierCoeff B (zoomLevel ((p + q) + 1) n F)
          (Fin.cons A (Fin.append P T.1))) ^ 2) ≤
      lemma319PaperBound ((p + q) + 1) (p + 1) n eps := by
  classical
  let hlen : (p + q) + (1 + n) = ((p + q) + 1) + n := by omega
  let F0 : HVertex (Fin ((p + q) + (1 + n))) V → ℝ := recastTupleFunction hlen F
  let target : Fin (1 + n) := ⟨0, by omega⟩
  have hF0 : BasisInvariant F0 := by
    dsimp [F0]
    exact recastTupleFunction_basisInvariant hlen hF
  have hpr0 : HPseudorandom F0 ((p + q) + 1) eps := by
    dsimp [F0]
    exact HPseudorandom.recastTupleFunction hlen hpr
  have h010 : ∀ x : HVertex (Fin ((p + q) + (1 + n))) V, F0 x = 0 ∨ F0 x = 1 := by
    intro x
    dsimp [F0]
    exact h01 (finTupleCast hlen x)
  have hsingle :=
    lemma319_singleTail_fixedPrefix_sq_le_of_prefix
      (p := p) (q := q) (n := 1 + n) hB hA hF0 hpr0 h010 P target (by omega)
      hprefix
  have hcoeff (T : fixedPrefixIndependentCompletions (q := q) A P) :
      fourierCoeff B (zoomLevel ((p + q) + 1) n F)
          (Fin.cons A (Fin.append P T.1)) =
        fourierCoeff B F0 (Fin.append (Fin.append P T.1) (Pi.single target A)) := by
    have hzoom :
        fourierCoeff B (zoomLevel ((p + q) + 1) n F)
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
      fourierCoeff B (zoomLevel ((p + q) + 1) n F)
          (Fin.cons A (Fin.append P T.1))
          = fourierCoeff B F
              (Fin.append (Fin.cons A (Fin.append P T.1)) (fun _ : Fin n => 0)) := hzoom
      _ = fourierCoeff B F
            (finTupleCast hlen (Fin.append (Fin.append P T.1) (Pi.single target A))) := hsame
      _ = fourierCoeff B F0 (Fin.append (Fin.append P T.1) (Pi.single target A)) :=
            hrecast.symm
  have hsum_eq :
      (∑ T : fixedPrefixIndependentCompletions (q := q) A P,
          (fourierCoeff B (zoomLevel ((p + q) + 1) n F)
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
        ≤ lemma319SingleTailBound p q (1 + n) eps := hsingle
    _ = lemma319PaperBound ((p + q) + 1) (p + 1) n eps := by
          dsimp [lemma319SingleTailBound, lemma319PaperBound]
          rw [show ((p + q) + p + 2) * ((p + q) + (1 + n)) =
            (((p + q) + 1) + (p + 1)) * (((p + q) + 1) + n) by ring]

/-- Generic positive fixed-prefix estimate in unrestricted completion form. -/
theorem lemma319_fixedCharacters_sq_le_of_prefix
    {p q n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (A : V) (P : Fin p → V)
    {F : HVertex (Fin (((p + q) + 1) + n)) V → ℝ} (hF : BasisInvariant F)
    {eps : ℝ} (hpr : HPseudorandom F ((p + q) + 1) eps)
    (h01 : ∀ x, F x = 0 ∨ F x = 1)
    (hprefix :
      ∀ {W : Type u} [Fintype W] [DecidableEq W] [AddCommGroup W] [Module F2 W]
        [FiniteDimensional F2 W],
        (B' : Pairing W) → PairingOrthogonal B' →
        {G : HVertex (Fin ((p + q) + (1 + n))) W → ℝ} → BasisInvariant G →
        HPseudorandom G (p + q) eps → (∀ x, G x = 0 ∨ G x = 1) →
        (P' : Fin p → W) →
        lemma319PrefixIndependentMass B' G P' ≤
          lemma319PaperBound (p + q) p (1 + n) eps) :
    (∑ T : Fin q → V,
        (fourierCoeff B (zoomLevel ((p + q) + 1) n F)
          (Fin.cons A (Fin.append P T))) ^ 2) ≤
      lemma319PaperBound ((p + q) + 1) (p + 1) n eps := by
  classical
  have heps_nonneg : 0 ≤ eps := by
    have havg_nonneg : 0 ≤ Probability.avg F := by
      apply Probability.avg_nonneg
      intro x
      rcases h01 x with hx | hx <;> simp [hx]
    exact havg_nonneg.trans hpr.avg_le_eps
  have hrhs_nonneg : 0 ≤ lemma319PaperBound ((p + q) + 1) (p + 1) n eps := by
    dsimp [lemma319PaperBound]
    exact div_nonneg (mul_nonneg (by positivity) heps_nonneg) (by positivity)
  by_cases hA : A = 0
  · have hsum_zero :
        (∑ T : Fin q → V,
            (fourierCoeff B (zoomLevel ((p + q) + 1) n F)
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
    exact lemma319_fixedCharacters_independent_sq_le_of_prefix
      B hB hA P hF hpr h01 hprefix

/--
Uniform positive-prefix form of TR18-006 Lemma 3.19.

The proof is an induction on the prefix length.  The
base case is the `j = 1` theorem; the step proves the
fixed-character estimate from the induction hypothesis and then restricts the
full completion sum to independent completions of the successor prefix.
-/
theorem lemma319_prefixIndependentMass_succ_le_paper
    {p q n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin (((p + 1) + q) + n)) V → ℝ} (hF : BasisInvariant F)
    {eps : ℝ} (hpr : HPseudorandom F ((p + 1) + q) eps)
    (h01 : ∀ x, F x = 0 ∨ F x = 1) (P : Fin (p + 1) → V) :
    lemma319PrefixIndependentMass B F P ≤ lemma319PaperBound ((p + 1) + q) (p + 1) n eps := by
  induction p generalizing q n V with
  | zero =>
      dsimp [lemma319PrefixIndependentMass, lemma319PaperBound]
      exact sum_fourierCoeff_zoomLevel_onePrefix_independent_sq_le_j1_paper
        B hB hF hpr h01 P
  | succ p ih =>
      classical
      let Ptail : Fin (p + 1) → V := fun i => P i.succ
      let hlen : (((p + 1) + q) + 1) + n = ((((p + 1) + 1) + q) + n) := by
        omega
      let F0 : HVertex (Fin ((((p + 1) + q) + 1) + n)) V → ℝ :=
        recastTupleFunction hlen F
      let lower : ℝ := lemma319PaperBound (((p + 1) + 1) + q) ((p + 1) + 1) n eps
      let coeff : (Fin q → V) → ℝ := fun T =>
        (fourierCoeff B (zoomLevel (((p + 1) + q) + 1) n F0)
          (Fin.cons (P 0) (Fin.append Ptail T))) ^ 2
      have hF0 : BasisInvariant F0 := by
        dsimp [F0]
        exact recastTupleFunction_basisInvariant hlen hF
      have hpr0 : HPseudorandom F0 (((p + 1) + q) + 1) eps := by
        dsimp [F0]
        exact HPseudorandom.recastTupleFunction hlen (hpr.mono_rank (by omega))
      have h010 :
          ∀ x : HVertex (Fin ((((p + 1) + q) + 1) + n)) V, F0 x = 0 ∨ F0 x = 1 := by
        intro x
        dsimp [F0]
        exact h01 (finTupleCast hlen x)
      have hprefix :
          ∀ {W : Type u} [Fintype W] [DecidableEq W] [AddCommGroup W] [Module F2 W]
            [FiniteDimensional F2 W],
            (B' : Pairing W) → PairingOrthogonal B' →
            {G : HVertex (Fin (((p + 1) + q) + (1 + n))) W → ℝ} →
            BasisInvariant G → HPseudorandom G ((p + 1) + q) eps →
            (∀ x, G x = 0 ∨ G x = 1) → (P' : Fin (p + 1) → W) →
            lemma319PrefixIndependentMass B' G P' ≤
              lemma319PaperBound ((p + 1) + q) (p + 1) (1 + n) eps := by
        intro W _ _ _ _ _ B' hB' G hG hprG h01G P'
        exact ih (q := q) (n := 1 + n) (V := W) B' hB' hG hprG h01G P'
      have hfull :
          (∑ T : Fin q → V, coeff T) ≤ lower := by
        dsimp [coeff, lower, F0, Ptail]
        have hbound :=
          lemma319_fixedCharacters_sq_le_of_prefix
            (p := p + 1) (q := q) (n := n) B hB (P 0)
            (fun i : Fin (p + 1) => P i.succ) hF0 hpr0 h010 hprefix
        calc
          (∑ T : Fin q → V,
              fourierCoeff B (zoomLevel (((p + 1) + q) + 1) n F0)
                  (Fin.cons (P 0) (Fin.append (fun i : Fin (p + 1) => P i.succ) T)) ^
                2)
              ≤ lemma319PaperBound (((p + 1) + q) + 1) ((p + 1) + 1) n eps :=
                hbound
          _ = lemma319PaperBound (((p + 1) + 1) + q) ((p + 1) + 1) n eps := by
                rw [show (((p + 1) + q) + 1) = (((p + 1) + 1) + q) by omega]
      have hsum_eq :
          lemma319PrefixIndependentMass B F P =
            ∑ T : prefixIndependentCompletions (q := q) P, coeff T.1 := by
        dsimp [lemma319PrefixIndependentMass]
        apply Finset.sum_congr rfl
        intro T _
        dsimp [coeff, F0, Ptail]
        rw [fourierCoeff_zoomLevel_append_succPrefix_eq_cons_recast
          (p := p + 1) (q := q) (n := n) B F P T.1]
      have hsub :
          (∑ T : prefixIndependentCompletions (q := q) P, coeff T.1) ≤
            ∑ T : Fin q → V, coeff T :=
        sum_prefixIndependentCompletions_le_sum_of_nonneg P coeff (fun T => sq_nonneg _)
      rw [hsum_eq]
      exact hsub.trans hfull

/-- Uniform fixed-character form of TR18-006 Lemma 3.19. -/
theorem lemma319_fixedCharacters_sq_le_paper
    {p q n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (A : V) (P : Fin p → V)
    {F : HVertex (Fin (((p + q) + 1) + n)) V → ℝ} (hF : BasisInvariant F)
    {eps : ℝ} (hpr : HPseudorandom F ((p + q) + 1) eps)
    (h01 : ∀ x, F x = 0 ∨ F x = 1) :
    (∑ T : Fin q → V,
        (fourierCoeff B (zoomLevel ((p + q) + 1) n F)
          (Fin.cons A (Fin.append P T))) ^ 2) ≤
      lemma319PaperBound ((p + q) + 1) (p + 1) n eps := by
  cases p with
  | zero =>
      classical
      let hlen : (q + 1) + n = (0 + q + 1) + n := by omega
      let hrank : 0 + q + 1 = q + 1 := by omega
      let F0 : HVertex (Fin ((q + 1) + n)) V → ℝ := recastTupleFunction hlen F
      have hF0 : BasisInvariant F0 := by
        dsimp [F0]
        exact recastTupleFunction_basisInvariant hlen hF
      have hpr0 : HPseudorandom F0 (q + 1) eps := by
        dsimp [F0]
        have hraw : HPseudorandom (recastTupleFunction hlen F) (0 + q + 1) eps :=
          HPseudorandom.recastTupleFunction hlen hpr
        exact hraw.mono_rank (by omega)
      have h010 : ∀ x : HVertex (Fin ((q + 1) + n)) V, F0 x = 0 ∨ F0 x = 1 := by
        intro x
        dsimp [F0]
        exact h01 (finTupleCast hlen x)
      have hbase :=
        sum_fourierCoeff_zoomLevel_succ_fixedCharacter_sq_le_j1_paper
          (r := q) (n := n) B hB hF0 hpr0 h010 A
      have hfun :
          zoomLevel (q + 1) n F0 =
            recastTupleFunction hrank.symm (zoomLevel (0 + q + 1) n F) := by
        dsimp [F0, hlen, hrank]
        exact zoomLevel_recastTupleFunction_rank_eq
          (r₁ := 0 + q + 1) (r₂ := q + 1) (n := n) (by omega) F
      have hcoeff (T : Fin q → V) :
          fourierCoeff B (zoomLevel (0 + q + 1) n F)
              (Fin.cons A (Fin.append P T)) =
            fourierCoeff B (zoomLevel (q + 1) n F0) (Fin.cons A T) := by
        symm
        calc
          fourierCoeff B (zoomLevel (q + 1) n F0) (Fin.cons A T)
              = fourierCoeff B
                  (recastTupleFunction hrank.symm (zoomLevel (0 + q + 1) n F))
                  (Fin.cons A T) := by
                rw [hfun]
          _ = fourierCoeff B (zoomLevel (0 + q + 1) n F)
                (finTupleCast hrank.symm (Fin.cons A T)) := by
                rw [fourierCoeff_recastTupleFunction hrank.symm]
          _ = fourierCoeff B (zoomLevel (0 + q + 1) n F)
                (Fin.cons A (Fin.append P T)) := by
                rw [finTupleCast_cons_eq_cons_append_emptyPrefix P A T]
      have hsum_eq :
          (∑ T : Fin q → V,
              (fourierCoeff B (zoomLevel (0 + q + 1) n F)
                (Fin.cons A (Fin.append P T))) ^ 2) =
            ∑ T : Fin q → V,
              (fourierCoeff B (zoomLevel (q + 1) n F0) (Fin.cons A T)) ^ 2 := by
        apply Finset.sum_congr rfl
        intro T _
        rw [hcoeff T]
      rw [hsum_eq]
      calc
        (∑ T : Fin q → V,
            (fourierCoeff B (zoomLevel (q + 1) n F0) (Fin.cons A T)) ^ 2)
            ≤ (((2 : ℝ) ^ (4 * (q + 1) * (q + 1)) * eps) /
                (2 : ℝ) ^ ((q + 2) * ((q + 1) + n))) := hbase
        _ = lemma319PaperBound (0 + q + 1) (0 + 1) n eps := by
              dsimp [lemma319PaperBound]
              rw [show q + 2 = (0 + q + 1) + (0 + 1) by omega]
              rw [show q + 1 = 0 + q + 1 by omega]
  | succ p =>
      have hprefix :
          ∀ {W : Type u} [Fintype W] [DecidableEq W] [AddCommGroup W] [Module F2 W]
            [FiniteDimensional F2 W],
            (B' : Pairing W) → PairingOrthogonal B' →
            {G : HVertex (Fin (((p + 1) + q) + (1 + n))) W → ℝ} →
            BasisInvariant G → HPseudorandom G ((p + 1) + q) eps →
            (∀ x, G x = 0 ∨ G x = 1) → (P' : Fin (p + 1) → W) →
            lemma319PrefixIndependentMass B' G P' ≤
              lemma319PaperBound ((p + 1) + q) (p + 1) (1 + n) eps := by
        intro W _ _ _ _ _ B' hB' G hG hprG h01G P'
        exact lemma319_prefixIndependentMass_succ_le_paper
          (p := p) (q := q) (n := 1 + n) B' hB' hG hprG h01G P'
      exact lemma319_fixedCharacters_sq_le_of_prefix
        (p := p + 1) (q := q) (n := n) B hB A P hF hpr h01 hprefix

/--
Positive-prefix form in the paper's appended-prefix convention.

The uniform fixed-character theorem uses `Fin.cons` for the first fixed
character; this lemma converts it back to a single appended fixed prefix.
-/
theorem lemma319_appendedPrefix_succ_le_paper
    {p q n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin (((p + 1) + q) + n)) V → ℝ} (hF : BasisInvariant F)
    {eps : ℝ} (hpr : HPseudorandom F ((p + 1) + q) eps)
    (h01 : ∀ x, F x = 0 ∨ F x = 1) (P : Fin (p + 1) → V) :
    (∑ T : Fin q → V,
        (fourierCoeff B (zoomLevel ((p + 1) + q) n F) (Fin.append P T)) ^ 2) ≤
      lemma319PaperBound ((p + 1) + q) (p + 1) n eps := by
  classical
  let Ptail : Fin p → V := fun i => P i.succ
  let hlen : (((p + q) + 1) + n) = (((p + 1) + q) + n) := by omega
  let F0 : HVertex (Fin (((p + q) + 1) + n)) V → ℝ := recastTupleFunction hlen F
  let coeff : (Fin q → V) → ℝ := fun T =>
    (fourierCoeff B (zoomLevel ((p + q) + 1) n F0)
      (Fin.cons (P 0) (Fin.append Ptail T))) ^ 2
  have hF0 : BasisInvariant F0 := by
    dsimp [F0]
    exact recastTupleFunction_basisInvariant hlen hF
  have hpr0 : HPseudorandom F0 ((p + q) + 1) eps := by
    dsimp [F0]
    exact HPseudorandom.recastTupleFunction hlen (hpr.mono_rank (by omega))
  have h010 : ∀ x : HVertex (Fin (((p + q) + 1) + n)) V, F0 x = 0 ∨ F0 x = 1 := by
    intro x
    dsimp [F0]
    exact h01 (finTupleCast hlen x)
  have hbound :
      (∑ T : Fin q → V, coeff T) ≤ lemma319PaperBound ((p + q) + 1) (p + 1) n eps := by
    dsimp [coeff, F0, Ptail]
    exact lemma319_fixedCharacters_sq_le_paper
      (p := p) (q := q) (n := n) B hB (P 0) (fun i : Fin p => P i.succ)
      hF0 hpr0 h010
  have hsum_eq :
      (∑ T : Fin q → V,
          (fourierCoeff B (zoomLevel ((p + 1) + q) n F) (Fin.append P T)) ^ 2) =
        ∑ T : Fin q → V, coeff T := by
    apply Finset.sum_congr rfl
    intro T _
    dsimp [coeff, F0, Ptail]
    rw [fourierCoeff_zoomLevel_append_succPrefix_eq_cons_recast
      (p := p) (q := q) (n := n) B F P T]
  rw [hsum_eq]
  calc
    (∑ T : Fin q → V, coeff T) ≤ lemma319PaperBound ((p + q) + 1) (p + 1) n eps :=
      hbound
    _ = lemma319PaperBound ((p + 1) + q) (p + 1) n eps := by
          rw [show (p + q) + 1 = (p + 1) + q by omega]

/--
**TR18-006 Lemma 3.19.**

The hypothesis `hhalf` is the paper assumption `r ≤ ell / 2`, written as
`r ≤ n` after parametrizing the ambient length as `ell = r + n`.

The proof uses the uniform positive-prefix induction above.  The only separate
case is `j = r = n = 0`, where `zoomLevel 0` is constant and the indicator
pseudorandomness bound controls the square of its average directly.
-/
theorem lemma319_fixedPrefixMass_le_paper {j r n : ℕ} (hjr : j ≤ r) (hhalf : r ≤ n)
    {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin (r + n)) V → ℝ} (hF : BasisInvariant F)
    {eps : ℝ} (hpr : HPseudorandom F r eps)
    (h01 : ∀ x, F x = 0 ∨ F x = 1) (P : Fin j → V) :
    lemma319FixedPrefixMass hjr B F P ≤ lemma319PaperBound r j n eps := by
  classical
  cases j with
  | zero =>
      by_cases hrn : r < r + n
      · have hsum_eq :
            lemma319FixedPrefixMass hjr B F P =
              ∑ T : Fin r → V, (fourierCoeff B (zoomLevel r n F) T) ^ 2 := by
          dsimp [lemma319FixedPrefixMass]
          apply Finset.sum_congr rfl
          intro T _
          rw [finTupleCast_append_emptyPrefix P T]
        rw [hsum_eq]
        exact sum_all_fourierCoeff_zoomLevel_sq_le_paper_mul_eps hrn B hB hF hpr h01
      · have hr0 : r = 0 := by omega
        have hn0 : n = 0 := by omega
        subst r
        subst n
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
        have hcoeff :
            fourierCoeff B (zoomLevel 0 0 F)
                (finTupleCast (by omega : 0 + (0 - 0) = 0) (Fin.append P Tzero)) =
              Probability.avg F := by
          rw [finTupleCast_append_emptyPrefix P Tzero]
          have hTzero : Tzero = fun _ : Fin 0 => (0 : V) := by
            funext i
            exact Fin.elim0 i
          rw [hTzero]
          rw [fourierCoeff_zeroFrequency]
          change Probability.avg (zoomLevel 0 0 F) = Probability.avg F
          rw [show zoomLevel 0 0 F = fun _ : HVertex (Fin 0) V => Probability.avg F by
            funext x
            rw [zoomLevel_zero]]
          rw [Probability.avg_const]
        have hsq_le_eps : (Probability.avg F) ^ 2 ≤ eps := by
          have havg_nonneg : 0 ≤ Probability.avg F := by
            apply Probability.avg_nonneg
            intro x
            rcases h01 x with hx | hx <;> simp [hx]
          have havg_le_one : Probability.avg F ≤ 1 := by
            have hcomp_nonneg :
                0 ≤ Probability.avg (fun x : HVertex (Fin (0 + 0)) V => 1 - F x) := by
              apply Probability.avg_nonneg
              intro x
              rcases h01 x with hx | hx <;> simp [hx]
            have hcomp :
                Probability.avg (fun x : HVertex (Fin (0 + 0)) V => 1 - F x) =
                  1 - Probability.avg F := by
              rw [Probability.avg_sub, Probability.avg_const]
            nlinarith
          have hsq_le_avg : (Probability.avg F) ^ 2 ≤ Probability.avg F := by
            nlinarith
          exact hsq_le_avg.trans hpr.avg_le_eps
        dsimp [lemma319FixedPrefixMass, lemma319PaperBound]
        rw [hsum_single]
        rw [hcoeff]
        simpa using hsq_le_eps
  | succ p =>
      let q : ℕ := r - (p + 1)
      have hp_le_r : p + 1 ≤ r := hjr
      let hlen : (((p + 1) + q) + n) = r + n := by
        dsimp [q]
        omega
      let hrank : r = (p + 1) + q := by
        dsimp [q]
        omega
      let F0 : HVertex (Fin (((p + 1) + q) + n)) V → ℝ := recastTupleFunction hlen F
      have hF0 : BasisInvariant F0 := by
        dsimp [F0]
        exact recastTupleFunction_basisInvariant hlen hF
      have hpr0 : HPseudorandom F0 ((p + 1) + q) eps := by
        dsimp [F0]
        have hraw : HPseudorandom (recastTupleFunction hlen F) r eps :=
          HPseudorandom.recastTupleFunction hlen hpr
        exact hraw.mono_rank (by dsimp [q]; omega)
      have h010 :
          ∀ x : HVertex (Fin (((p + 1) + q) + n)) V, F0 x = 0 ∨ F0 x = 1 := by
        intro x
        dsimp [F0]
        exact h01 (finTupleCast hlen x)
      have hfun :
          zoomLevel ((p + 1) + q) n F0 =
            recastTupleFunction hrank.symm (zoomLevel r n F) := by
        dsimp [F0, hlen, hrank, q]
        exact zoomLevel_recastTupleFunction_rank_eq
          (r₁ := r) (r₂ := (p + 1) + (r - (p + 1))) (n := n) (by omega) F
      have hcoeff (T : Fin q → V) :
          fourierCoeff B (zoomLevel r n F)
              (finTupleCast (by omega : (p + 1) + (r - (p + 1)) = r)
                (Fin.append P T)) =
            fourierCoeff B (zoomLevel ((p + 1) + q) n F0) (Fin.append P T) := by
        symm
        calc
          fourierCoeff B (zoomLevel ((p + 1) + q) n F0) (Fin.append P T)
              = fourierCoeff B (recastTupleFunction hrank.symm (zoomLevel r n F))
                  (Fin.append P T) := by
                rw [hfun]
          _ = fourierCoeff B (zoomLevel r n F)
                (finTupleCast hrank.symm (Fin.append P T)) := by
                rw [fourierCoeff_recastTupleFunction hrank.symm]
          _ = fourierCoeff B (zoomLevel r n F)
                (finTupleCast (by omega : (p + 1) + (r - (p + 1)) = r)
                  (Fin.append P T)) := by
                rfl
      have hsum_eq :
          lemma319FixedPrefixMass hjr B F P =
            ∑ T : Fin q → V,
              (fourierCoeff B (zoomLevel ((p + 1) + q) n F0) (Fin.append P T)) ^ 2 := by
        dsimp [lemma319FixedPrefixMass, q]
        apply Finset.sum_congr rfl
        intro T _
        rw [hcoeff T]
      have hbound :=
        lemma319_appendedPrefix_succ_le_paper
          (p := p) (q := q) (n := n) B hB hF0 hpr0 h010 P
      rw [hsum_eq]
      calc
        (∑ T : Fin q → V,
            (fourierCoeff B (zoomLevel ((p + 1) + q) n F0) (Fin.append P T)) ^ 2)
            ≤ lemma319PaperBound ((p + 1) + q) (p + 1) n eps := hbound
        _ = lemma319PaperBound r (p + 1) n eps := by
              rw [show (p + 1) + q = r by dsimp [q]; omega]

end Grassmann.Pseudorandom
