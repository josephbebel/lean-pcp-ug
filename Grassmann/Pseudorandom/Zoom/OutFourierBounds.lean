import Mathlib.Algebra.Order.Chebyshev
import Grassmann.Pseudorandom.Fourier.Parseval
import Grassmann.Pseudorandom.Fourier.SubmoduleParseval
import Grassmann.Pseudorandom.Fourier.SubmoduleFrequency
import Grassmann.Pseudorandom.Zoom.OutFourier
import Grassmann.Pseudorandom.Zoom.Lemma318

/-!
# Square bounds from the zoom-out Fourier identity

TR18-006 Lemma 3.19 uses Lemma 3.4 by squaring the solved coefficient identity
and applying Cauchy-Schwarz to the restricted coefficient together with the
avoiding-subspace sum.  This file proves that square-bound step, sums it over independent
prefix completions (with and without a fixed prefix), and bounds the two contributions: the
restricted hyperplane term through Lemma 3.18 and Parseval on the hyperplane `W_A`, and the
avoiding term by reindexing it as a sum over prefix toggles.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open scoped BigOperators
open Boolean

universe u

/--
Cauchy-Schwarz for one distinguished term minus a finite sum: `(x - ∑ y)^2` is at most
`(|ι| + 1) (x^2 + ∑ y^2)`.
-/
theorem sub_sum_sq_le_card_succ_mul_sq_add_sum_sq {ι : Type*} [Fintype ι]
    (x : ℝ) (y : ι → ℝ) :
    (x - ∑ i : ι, y i) ^ 2 ≤
      (Fintype.card ι + 1 : ℝ) * (x ^ 2 + ∑ i : ι, (y i) ^ 2) := by
  classical
  let f : Option ι → ℝ
    | none => x
    | some i => -y i
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := f)
  have hsum :
      (∑ o : Option ι, f o) = x - ∑ i : ι, y i := by
    rw [Fintype.sum_option]
    simp [f]
    ring
  have hsumsq :
      (∑ o : Option ι, f o ^ 2) = x ^ 2 + ∑ i : ι, (y i) ^ 2 := by
    rw [Fintype.sum_option]
    simp [f]
  have hcard : Fintype.card (Option ι) = Fintype.card ι + 1 := by
    simp
  simpa [hsum, hsumsq, hcard] using hcs

/--
Square-bound form of the solved TR18-006 Lemma 3.4 identity.

The coefficient with one canonical `A` tail is bounded by the squared restricted
coefficient plus the squared avoiding-subspace coefficients, with the exact
finite Cauchy cardinality factor.
-/
theorem fourierCoeff_single_tail_sq_le_inv_tailCount_sq_mul_card_succ
    {r n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {B : Pairing V} (hB : PairingOrthogonal B)
    {A : V} {T : Fin r → V} (hAT : LinearIndependent F2 (Fin.cons A T))
    {F : HVertex (Fin (r + n)) V → ℝ} (hF : BasisInvariant F)
    (target : Fin n) (hn : 0 < n) :
    (fourierCoeff B F (Fin.append T (Pi.single target A))) ^ 2 ≤
      ((zoomOutTailCount r n : ℝ)⁻¹) ^ 2 *
        ((Fintype.card (prefixAvoidingSubspace A T) + 1 : ℝ) *
          ((submoduleFourierCoeff B (orthogonalSubmodule B A)
                (submoduleTupleRestriction F (orthogonalSubmodule B A))
                (Fin.append T (fun _ : Fin n => 0))) ^ 2 +
            ∑ D : prefixAvoidingSubspace A T,
              (prefixAvoidingSubspaceFourierCoeff B F A T hAT D) ^ 2)) := by
  classical
  let restricted : ℝ :=
    submoduleFourierCoeff B (orthogonalSubmodule B A)
      (submoduleTupleRestriction F (orthogonalSubmodule B A))
      (Fin.append T (fun _ : Fin n => 0))
  let avoid : prefixAvoidingSubspace A T → ℝ :=
    prefixAvoidingSubspaceFourierCoeff B F A T hAT
  let coeff : ℝ := fourierCoeff B F (Fin.append T (Pi.single target A))
  let invCount : ℝ := ((zoomOutTailCount r n : ℝ)⁻¹)
  have hcoeff :
      coeff = invCount * (restricted - ∑ D : prefixAvoidingSubspace A T, avoid D) := by
    dsimp [coeff, invCount, restricted, avoid]
    exact fourierCoeff_single_tail_eq_inv_tailCount_mul_restricted_sub_avoidingSubspace_sum
      hB hAT hF target hn
  have hsplit :=
    sub_sum_sq_le_card_succ_mul_sq_add_sum_sq restricted avoid
  calc
    (fourierCoeff B F (Fin.append T (Pi.single target A))) ^ 2
        = coeff ^ 2 := by
          rfl
    _ = (invCount * (restricted - ∑ D : prefixAvoidingSubspace A T, avoid D)) ^ 2 := by
          rw [hcoeff]
    _ = invCount ^ 2 * (restricted - ∑ D : prefixAvoidingSubspace A T, avoid D) ^ 2 := by
          ring
    _ ≤ invCount ^ 2 *
          ((Fintype.card (prefixAvoidingSubspace A T) + 1 : ℝ) *
            (restricted ^ 2 + ∑ D : prefixAvoidingSubspace A T, avoid D ^ 2)) := by
          exact mul_le_mul_of_nonneg_left hsplit (sq_nonneg invCount)
    _ = ((zoomOutTailCount r n : ℝ)⁻¹) ^ 2 *
        ((Fintype.card (prefixAvoidingSubspace A T) + 1 : ℝ) *
          ((submoduleFourierCoeff B (orthogonalSubmodule B A)
                (submoduleTupleRestriction F (orthogonalSubmodule B A))
                (Fin.append T (fun _ : Fin n => 0))) ^ 2 +
            ∑ D : prefixAvoidingSubspace A T,
              (prefixAvoidingSubspaceFourierCoeff B F A T hAT D) ^ 2)) := by
          rfl

/--
The square bound `fourierCoeff_single_tail_sq_le_inv_tailCount_sq_mul_card_succ` with the
number of avoiding subspaces counted as `2^r`.
-/
theorem fourierCoeff_single_tail_sq_le_inv_tailCount_sq_mul_two_pow_succ
    {r n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {B : Pairing V} (hB : PairingOrthogonal B)
    {A : V} {T : Fin r → V} (hAT : LinearIndependent F2 (Fin.cons A T))
    {F : HVertex (Fin (r + n)) V → ℝ} (hF : BasisInvariant F)
    (target : Fin n) (hn : 0 < n) :
    (fourierCoeff B F (Fin.append T (Pi.single target A))) ^ 2 ≤
      ((zoomOutTailCount r n : ℝ)⁻¹) ^ 2 *
        (((2 ^ r : ℕ) + 1 : ℝ) *
          ((submoduleFourierCoeff B (orthogonalSubmodule B A)
                (submoduleTupleRestriction F (orthogonalSubmodule B A))
                (Fin.append T (fun _ : Fin n => 0))) ^ 2 +
            ∑ D : prefixAvoidingSubspace A T,
              (prefixAvoidingSubspaceFourierCoeff B F A T hAT D) ^ 2)) := by
  have h :=
    fourierCoeff_single_tail_sq_le_inv_tailCount_sq_mul_card_succ
      hB hAT hF target hn
  rw [card_prefixAvoidingSubspace_of_linearIndependent_cons hAT] at h
  exact h

/-- The tail-toggle count is at least half of the full toggle cube when the tail is nonempty. -/
theorem half_two_pow_le_zoomOutTailCount (r n : ℕ) (hn : 0 < n) :
    (2 : ℝ) ^ (r + n) / 2 ≤ (zoomOutTailCount r n : ℝ) := by
  have hsub : 2 ^ r ≤ 2 ^ (r + n) := by
    exact Nat.pow_le_pow_right (by omega : 0 < 2) (Nat.le_add_right r n)
  have hcast :
      (zoomOutTailCount r n : ℝ) = (2 : ℝ) ^ (r + n) - (2 : ℝ) ^ r := by
    rw [zoomOutTailCount, Nat.cast_sub hsub]
    norm_num
  have hfactor : 1 ≤ (2 : ℝ) ^ n / 2 := by
    cases n with
    | zero =>
        omega
    | succ m =>
        rw [pow_succ]
        calc
          1 ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
          _ = (2 : ℝ) ^ m * 2 / 2 := by ring
  have hpow : (2 : ℝ) ^ r ≤ (2 : ℝ) ^ (r + n) / 2 := by
    rw [pow_add]
    calc
      (2 : ℝ) ^ r = (2 : ℝ) ^ r * 1 := by ring
      _ ≤ (2 : ℝ) ^ r * ((2 : ℝ) ^ n / 2) := by
            exact mul_le_mul_of_nonneg_left hfactor (by positivity)
      _ = (2 : ℝ) ^ r * (2 : ℝ) ^ n / 2 := by ring
  rw [hcast]
  linarith

/-- The finite Cauchy cardinality factor is bounded by `2^(r+1)`. -/
theorem real_two_pow_add_one_le_two_pow_succ (r : ℕ) :
    ((2 ^ r : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ (r + 1) := by
  have hnat : 2 ^ r + 1 ≤ 2 ^ (r + 1) := by
    have hone : 1 ≤ 2 ^ r := by
      exact Nat.succ_le_of_lt (Nat.pow_pos (by omega : 0 < 2))
    calc
      2 ^ r + 1 ≤ 2 ^ r + 2 ^ r := Nat.add_le_add_left hone _
      _ = 2 ^ (r + 1) := by
            rw [pow_succ]
            omega
  exact_mod_cast hnat

/--
Crude normalization of the Lemma 3.4 square factor. With a nonempty tail, the exact factor
`(2^(r+n)-2^r)^{-2} * (2^r+1)` is at most `(2 / 2^(r+n))^2 * 2^(r+1)`.
-/
theorem inv_tailCount_sq_mul_two_pow_succ_le_crude (r n : ℕ) (hn : 0 < n) :
    ((zoomOutTailCount r n : ℝ)⁻¹) ^ 2 * (((2 ^ r : ℕ) : ℝ) + 1) ≤
      ((2 : ℝ) / (2 : ℝ) ^ (r + n)) ^ 2 * (2 : ℝ) ^ (r + 1) := by
  have hhalf_pos : 0 < (2 : ℝ) ^ (r + n) / 2 := by positivity
  have hcount_ge := half_two_pow_le_zoomOutTailCount r n hn
  have hcount_pos : 0 < (zoomOutTailCount r n : ℝ) :=
    lt_of_lt_of_le hhalf_pos hcount_ge
  have hinv :
      (zoomOutTailCount r n : ℝ)⁻¹ ≤ ((2 : ℝ) ^ (r + n) / 2)⁻¹ :=
    (inv_le_inv₀ hcount_pos hhalf_pos).2 hcount_ge
  have hinv_sq :
      ((zoomOutTailCount r n : ℝ)⁻¹) ^ 2 ≤ (((2 : ℝ) ^ (r + n) / 2)⁻¹) ^ 2 := by
    exact pow_le_pow_left₀ (by positivity) hinv 2
  have hhalf_inv :
      (((2 : ℝ) ^ (r + n) / 2)⁻¹) ^ 2 =
        ((2 : ℝ) / (2 : ℝ) ^ (r + n)) ^ 2 := by
    field_simp [pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)]
  have hcard := real_two_pow_add_one_le_two_pow_succ r
  calc
    ((zoomOutTailCount r n : ℝ)⁻¹) ^ 2 * (((2 ^ r : ℕ) : ℝ) + 1)
        ≤ (((2 : ℝ) ^ (r + n) / 2)⁻¹) ^ 2 *
            (((2 ^ r : ℕ) : ℝ) + 1) := by
          exact mul_le_mul_of_nonneg_right hinv_sq (by positivity)
    _ ≤ (((2 : ℝ) ^ (r + n) / 2)⁻¹) ^ 2 * (2 : ℝ) ^ (r + 1) := by
          exact mul_le_mul_of_nonneg_left hcard (by positivity)
    _ = ((2 : ℝ) / (2 : ℝ) ^ (r + n)) ^ 2 * (2 : ℝ) ^ (r + 1) := by
          rw [hhalf_inv]

/--
Crude square bound after Lemma 3.4, with the factor `zoomOutCrudeFactor`. This is the form used
when summing the two induction contributions in TR18-006 Lemma 3.19.
-/
theorem fourierCoeff_single_tail_sq_le_crude
    {r n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {B : Pairing V} (hB : PairingOrthogonal B)
    {A : V} {T : Fin r → V} (hAT : LinearIndependent F2 (Fin.cons A T))
    {F : HVertex (Fin (r + n)) V → ℝ} (hF : BasisInvariant F)
    (target : Fin n) (hn : 0 < n) :
    (fourierCoeff B F (Fin.append T (Pi.single target A))) ^ 2 ≤
      (((2 : ℝ) / (2 : ℝ) ^ (r + n)) ^ 2 * (2 : ℝ) ^ (r + 1)) *
        ((submoduleFourierCoeff B (orthogonalSubmodule B A)
              (submoduleTupleRestriction F (orthogonalSubmodule B A))
              (Fin.append T (fun _ : Fin n => 0))) ^ 2 +
          ∑ D : prefixAvoidingSubspace A T,
            (prefixAvoidingSubspaceFourierCoeff B F A T hAT D) ^ 2) := by
  let inner : ℝ :=
    (submoduleFourierCoeff B (orthogonalSubmodule B A)
        (submoduleTupleRestriction F (orthogonalSubmodule B A))
        (Fin.append T (fun _ : Fin n => 0))) ^ 2 +
      ∑ D : prefixAvoidingSubspace A T,
        (prefixAvoidingSubspaceFourierCoeff B F A T hAT D) ^ 2
  have hbase :=
    fourierCoeff_single_tail_sq_le_inv_tailCount_sq_mul_two_pow_succ
      hB hAT hF target hn
  have hfactor := inv_tailCount_sq_mul_two_pow_succ_le_crude r n hn
  have hinner_nonneg : 0 ≤ inner := by
    dsimp [inner]
    positivity
  calc
    (fourierCoeff B F (Fin.append T (Pi.single target A))) ^ 2
        ≤ ((zoomOutTailCount r n : ℝ)⁻¹) ^ 2 *
            (((2 ^ r : ℕ) + 1 : ℝ) * inner) := by
          exact hbase
    _ = (((zoomOutTailCount r n : ℝ)⁻¹) ^ 2 * (((2 ^ r : ℕ) + 1 : ℝ))) *
          inner := by
          ring
    _ ≤ (((2 : ℝ) / (2 : ℝ) ^ (r + n)) ^ 2 * (2 : ℝ) ^ (r + 1)) *
          inner := by
          exact mul_le_mul_of_nonneg_right hfactor hinner_nonneg

/-- Independent prefix-frequency tuples after fixing the first frequency. -/
def consIndependentFrequencies {r : ℕ} {V : Type u}
    [AddCommGroup V] [Module F2 V] (A : V) :=
  {T : Fin r → V // LinearIndependent F2 (Fin.cons A T)}

noncomputable instance instFintypeConsIndependentFrequencies {r : ℕ} {V : Type u}
    [Fintype V] [AddCommGroup V] [Module F2 V] (A : V) :
    Fintype (consIndependentFrequencies (r := r) A) := by
  classical
  letI : DecidablePred (fun T : Fin r → V => LinearIndependent F2 (Fin.cons A T)) :=
    Classical.decPred _
  exact Subtype.fintype _

/-- The crude scalar factor `(2 / 2^(r+n))^2 * 2^(r+1)` produced by the solved zoom-out
coefficient identity (Lemma 3.4). -/
def zoomOutCrudeFactor (r n : ℕ) : ℝ :=
  ((2 : ℝ) / (2 : ℝ) ^ (r + n)) ^ 2 * (2 : ℝ) ^ (r + 1)

/-- The crude scalar factor is nonnegative. -/
theorem zoomOutCrudeFactor_nonneg (r n : ℕ) :
    0 ≤ zoomOutCrudeFactor r n := by
  dsimp [zoomOutCrudeFactor]
  positivity

/--
Scalar close for the fixed-prefix `j ≥ 1` induction step of TR18-006
Lemma 3.19.  The factors `2^q` and `2^p` are the restricted-frequency fiber
overcount and the shifted-prefix choices, respectively.
-/
theorem zoomOutCrudeFactor_fixedPrefix_components_le_paper
    (p q n : ℕ) {eps : ℝ} (heps : 0 ≤ eps) :
    let lower : ℝ :=
      ((2 : ℝ) ^ (4 * (p + q) * (p + q)) * eps) /
        (2 : ℝ) ^ (((p + q) + p) * ((p + q) + n))
    zoomOutCrudeFactor (p + q) n *
        (((2 ^ q : ℕ) : ℝ) * lower +
          ((2 ^ q : ℕ) : ℝ) * (((2 ^ p : ℕ) : ℝ) * lower)) ≤
      (((2 : ℝ) ^ (4 * ((p + q) + 1) * ((p + q) + 1)) * eps) /
        (2 : ℝ) ^ (((p + q) + p + 2) * ((p + q) + n))) := by
  dsimp only
  let lower : ℝ :=
    ((2 : ℝ) ^ (4 * (p + q) * (p + q)) * eps) /
      (2 : ℝ) ^ (((p + q) + p) * ((p + q) + n))
  have hlower_nonneg : 0 ≤ lower := by
    dsimp [lower]
    exact div_nonneg (mul_nonneg (by positivity) heps) (by positivity)
  have hcard :
      ((2 ^ q : ℕ) : ℝ) * (1 + ((2 ^ p : ℕ) : ℝ)) ≤
        (2 : ℝ) ^ ((p + q) + 1) := by
    have hp := real_two_pow_add_one_le_two_pow_succ p
    calc
      ((2 ^ q : ℕ) : ℝ) * (1 + ((2 ^ p : ℕ) : ℝ))
          = (2 : ℝ) ^ q * (((2 ^ p : ℕ) : ℝ) + 1) := by
            rw [Nat.cast_pow]
            norm_num
            ring
      _ ≤ (2 : ℝ) ^ q * (2 : ℝ) ^ (p + 1) := by
            exact mul_le_mul_of_nonneg_left hp (by positivity)
      _ = (2 : ℝ) ^ ((p + q) + 1) := by
            rw [← pow_add]
            congr 1
            omega
  have hinner :
      ((2 ^ q : ℕ) : ℝ) * lower +
          ((2 ^ q : ℕ) : ℝ) * (((2 ^ p : ℕ) : ℝ) * lower) ≤
        (2 : ℝ) ^ ((p + q) + 1) * lower := by
    calc
      ((2 ^ q : ℕ) : ℝ) * lower +
          ((2 ^ q : ℕ) : ℝ) * (((2 ^ p : ℕ) : ℝ) * lower)
          = ((2 ^ q : ℕ) : ℝ) * (1 + ((2 ^ p : ℕ) : ℝ)) * lower := by
            ring
      _ ≤ (2 : ℝ) ^ ((p + q) + 1) * lower := by
            exact mul_le_mul_of_nonneg_right hcard hlower_nonneg
  have hcomponent :
      zoomOutCrudeFactor (p + q) n * ((2 : ℝ) ^ ((p + q) + 1) * lower) =
        ((2 : ℝ) ^ (4 * (p + q) * (p + q) + (2 * (p + q) + 4)) * eps) /
          (2 : ℝ) ^ (((p + q) + p + 2) * ((p + q) + n)) := by
    dsimp [zoomOutCrudeFactor, lower]
    field_simp [pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)]
    ring_nf
  have hpow :
      (2 : ℝ) ^ (4 * (p + q) * (p + q) + (2 * (p + q) + 4)) ≤
        (2 : ℝ) ^ (4 * ((p + q) + 1) * ((p + q) + 1)) := by
    apply pow_le_pow_right₀
    · norm_num
    · nlinarith [sq_nonneg ((p + q) : ℤ)]
  calc
    zoomOutCrudeFactor (p + q) n *
        (((2 ^ q : ℕ) : ℝ) * lower +
          ((2 ^ q : ℕ) : ℝ) * (((2 ^ p : ℕ) : ℝ) * lower))
        ≤ zoomOutCrudeFactor (p + q) n * ((2 : ℝ) ^ ((p + q) + 1) * lower) := by
          exact mul_le_mul_of_nonneg_left hinner (zoomOutCrudeFactor_nonneg (p + q) n)
    _ = ((2 : ℝ) ^ (4 * (p + q) * (p + q) + (2 * (p + q) + 4)) * eps) /
          (2 : ℝ) ^ (((p + q) + p + 2) * ((p + q) + n)) := hcomponent
    _ ≤ (((2 : ℝ) ^ (4 * ((p + q) + 1) * ((p + q) + 1)) * eps) /
        (2 : ℝ) ^ (((p + q) + p + 2) * ((p + q) + n))) := by
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hpow heps) (by positivity)

/-- Appending a zero tail is injective on independent prefix-frequency tuples. -/
theorem consIndependentFrequencies_append_zero_injective {r n : ℕ} {V : Type u}
    [AddCommGroup V] [Module F2 V] {A : V} :
    Function.Injective
      (fun T : consIndependentFrequencies (r := r) A =>
        Fin.append T.1 (fun _ : Fin n => 0)) := by
  intro T U hTU
  apply Subtype.ext
  funext i
  simpa using congr_fun hTU (Fin.castAdd n i)

/--
The zero-tail independent-prefix coefficient slice is bounded by the full
ambient Parseval mass.
-/
theorem sum_consIndependent_fourierCoeff_append_zero_sq_le_avg_sq
    {r n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {B : Pairing V} (hB : PairingOrthogonal B) {A : V}
    (F : HVertex (Fin (r + n)) V → ℝ) :
    (∑ T : consIndependentFrequencies (r := r) A,
        (fourierCoeff B F (Fin.append T.1 (fun _ : Fin n => 0))) ^ 2) ≤
      Probability.avg (fun x : HVertex (Fin (r + n)) V => F x ^ 2) := by
  classical
  let embed : consIndependentFrequencies (r := r) A → Fin (r + n) → V := fun T =>
    Fin.append T.1 (fun _ : Fin n => 0)
  let f : (Fin (r + n) → V) → ℝ := fun S => (fourierCoeff B F S) ^ 2
  have hinj : Function.Injective embed :=
    consIndependentFrequencies_append_zero_injective (n := n)
  have hmap :
      (∑ T : consIndependentFrequencies (r := r) A, f (embed T)) =
        ∑ S ∈ (Finset.univ.map ⟨embed, hinj⟩), f S := by
    simp
  calc
    (∑ T : consIndependentFrequencies (r := r) A,
        (fourierCoeff B F (Fin.append T.1 (fun _ : Fin n => 0))) ^ 2)
        = ∑ T : consIndependentFrequencies (r := r) A, f (embed T) := by
          rfl
    _ = ∑ S ∈ (Finset.univ.map ⟨embed, hinj⟩), f S := hmap
    _ ≤ ∑ S : Fin (r + n) → V, f S := by
          exact Finset.sum_le_univ_sum_of_nonneg
            (s := Finset.univ.map ⟨embed, hinj⟩) (fun S => sq_nonneg _)
    _ = Probability.avg (fun x : HVertex (Fin (r + n)) V => F x ^ 2) := by
          dsimp [f]
          exact sum_fourierCoeff_sq_eq_avg_sq B hB F

/--
The zero-tail independent-prefix coefficient slice is bounded by the lower
zoom-level Fourier mass.  This is the ambient counterpart of the hyperplane
bound used in the `j ≥ 1` induction.
-/
theorem sum_consIndependent_fourierCoeff_append_zero_sq_le_zoomLevel_sum
    {r n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {B : Pairing V} (hB : PairingOrthogonal B) {A : V}
    {F : HVertex (Fin (r + n)) V → ℝ} (hF : BasisInvariant F) :
    (∑ T : consIndependentFrequencies (r := r) A,
        (fourierCoeff B F (Fin.append T.1 (fun _ : Fin n => 0))) ^ 2) ≤
      ∑ S : Fin r → V, (fourierCoeff B (zoomLevel r n F) S) ^ 2 := by
  classical
  let embed : consIndependentFrequencies (r := r) A → Fin r → V := fun T => T.1
  let f : (Fin r → V) → ℝ := fun S => (fourierCoeff B (zoomLevel r n F) S) ^ 2
  have hinj : Function.Injective embed := by
    intro T U hTU
    exact Subtype.ext hTU
  have hcoeff :
      (∑ T : consIndependentFrequencies (r := r) A,
          (fourierCoeff B F (Fin.append T.1 (fun _ : Fin n => 0))) ^ 2) =
        ∑ T : consIndependentFrequencies (r := r) A, f (embed T) := by
    apply Finset.sum_congr rfl
    intro T _
    dsimp [f, embed]
    have hlin : LinearIndependent F2 T.1 := (linearIndependent_finCons.mp T.2).1
    have hcoeffT :
        fourierCoeff B (zoomLevel r n F) T.1 =
          fourierCoeff B F (Fin.append T.1 (fun _ : Fin n => 0)) :=
      fourierCoeff_zoomLevel_eq_fourierCoeff_append_zero_of_linearIndependent
        B hB hF hlin
    rw [← hcoeffT]
  have hmap :
      (∑ T : consIndependentFrequencies (r := r) A, f (embed T)) =
        ∑ S ∈ (Finset.univ.map ⟨embed, hinj⟩), f S := by
    simp
  calc
    (∑ T : consIndependentFrequencies (r := r) A,
        (fourierCoeff B F (Fin.append T.1 (fun _ : Fin n => 0))) ^ 2)
        = ∑ T : consIndependentFrequencies (r := r) A, f (embed T) := hcoeff
    _ = ∑ S ∈ (Finset.univ.map ⟨embed, hinj⟩), f S := hmap
    _ ≤ ∑ S : Fin r → V, f S := by
          exact Finset.sum_le_univ_sum_of_nonneg
            (s := Finset.univ.map ⟨embed, hinj⟩) (fun S => sq_nonneg _)
    _ = ∑ S : Fin r → V, (fourierCoeff B (zoomLevel r n F) S) ^ 2 := by
          rfl

/--
The zero-tail independent-prefix restricted coefficient slice is bounded by the
full ambient-indexed Parseval mass on the orthogonal hyperplane.
-/
theorem sum_consIndependent_submoduleFourierCoeff_append_zero_sq_le_two_pow_mul_avg_sq
    {r n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    {B : Pairing V} (hB : PairingOrthogonal B) {A : V} (hA : A ≠ 0)
    (G : HVertex (Fin (r + n)) (orthogonalSubmodule B A) → ℝ) :
    (∑ T : consIndependentFrequencies (r := r) A,
        (submoduleFourierCoeff B (orthogonalSubmodule B A) G
          (Fin.append T.1 (fun _ : Fin n => 0))) ^ 2) ≤
      (2 : ℝ) ^ (r + n) *
        Probability.avg (fun x : HVertex (Fin (r + n)) (orthogonalSubmodule B A) => G x ^ 2) := by
  classical
  let embed : consIndependentFrequencies (r := r) A → Fin (r + n) → V := fun T =>
    Fin.append T.1 (fun _ : Fin n => 0)
  let f : (Fin (r + n) → V) → ℝ := fun s =>
    (submoduleFourierCoeff B (orthogonalSubmodule B A) G s) ^ 2
  have hinj : Function.Injective embed :=
    consIndependentFrequencies_append_zero_injective (n := n)
  have hmap :
      (∑ T : consIndependentFrequencies (r := r) A, f (embed T)) =
        ∑ s ∈ (Finset.univ.map ⟨embed, hinj⟩), f s := by
    simp
  calc
    (∑ T : consIndependentFrequencies (r := r) A,
        (submoduleFourierCoeff B (orthogonalSubmodule B A) G
          (Fin.append T.1 (fun _ : Fin n => 0))) ^ 2)
        = ∑ T : consIndependentFrequencies (r := r) A, f (embed T) := by
          rfl
    _ = ∑ s ∈ (Finset.univ.map ⟨embed, hinj⟩), f s := hmap
    _ ≤ ∑ s : Fin (r + n) → V, f s := by
          exact Finset.sum_le_univ_sum_of_nonneg (s := Finset.univ.map ⟨embed, hinj⟩)
            (fun s => sq_nonneg _)
    _ = (2 : ℝ) ^ (r + n) *
          Probability.avg (fun x : HVertex (Fin (r + n)) (orthogonalSubmodule B A) =>
            G x ^ 2) := by
          dsimp [f]
          exact sum_submoduleFourierCoeff_orthogonalSubmodule_sq_eq_two_pow_mul_avg_sq
            hB hA G

/--
Fibers of the hyperplane-restriction frequency map on independent completions
have size at most `2^r`; each coordinate may be toggled by the fixed character
`A`.
-/
theorem card_consIndependent_submoduleFrequencyTuple_fiber_le
    {r : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {B : Pairing V} (hB : PairingOrthogonal B) {A : V} (hA : A ≠ 0)
    (S : Fin r → orthogonalSubmodule B A) :
    (Finset.univ.filter (fun T : consIndependentFrequencies (r := r) A =>
        submoduleFrequencyTuple B (orthogonalSubmodule B A) T.1 = S)).card ≤ 2 ^ r := by
  classical
  let W : Submodule F2 V := orthogonalSubmodule B A
  let φ : consIndependentFrequencies (r := r) A → Fin r → W := fun T =>
    submoduleFrequencyTuple B W T.1
  change (Finset.univ.filter (fun T : consIndependentFrequencies (r := r) A =>
      φ T = S)).card ≤ 2 ^ r
  by_cases hnonempty : ∃ T : consIndependentFrequencies (r := r) A, φ T = S
  · rcases hnonempty with ⟨T0, hT0⟩
    let Pre := {T : consIndependentFrequencies (r := r) A // φ T = S}
    let Fiber := submoduleFrequencyTupleFiber B A T0.1
    let : Fintype Fiber := submoduleFrequencyTupleFiberFintype hB hA T0.1
    have hpre_card :
        (Finset.univ.filter
            (fun T : consIndependentFrequencies (r := r) A => φ T = S)).card =
          Fintype.card Pre := by
      dsimp [Pre]
      rw [Fintype.card_subtype]
    have hinj : Function.Injective (fun T : Pre => (⟨T.1.1, by
        have hTS : submoduleFrequencyTuple B W T.1.1 = S := T.2
        have hT0S : submoduleFrequencyTuple B W T0.1 = S := hT0
        exact hTS.trans hT0S.symm⟩ : Fiber)) := by
      intro T U hTU
      have hval : (⟨T.1.1, by
          have hTS : submoduleFrequencyTuple B W T.1.1 = S := T.2
          have hT0S : submoduleFrequencyTuple B W T0.1 = S := hT0
          exact hTS.trans hT0S.symm⟩ : Fiber).1 =
          (⟨U.1.1, by
            have hUS : submoduleFrequencyTuple B W U.1.1 = S := U.2
            have hT0S : submoduleFrequencyTuple B W T0.1 = S := hT0
            exact hUS.trans hT0S.symm⟩ : Fiber).1 :=
        congrArg (fun X : Fiber => X.1) hTU
      apply Subtype.ext
      exact Subtype.ext hval
    calc
      (Finset.univ.filter
          (fun T : consIndependentFrequencies (r := r) A => φ T = S)).card
          = Fintype.card Pre := hpre_card
      _ ≤ Fintype.card Fiber := Fintype.card_le_of_injective _ hinj
      _ = 2 ^ r := by
            dsimp [Fiber]
            rw [card_submoduleFrequencyTuple_orthogonalSubmodule_fiber hB hA T0.1]
            simp
  · have hempty :
        (Finset.univ.filter
            (fun T : consIndependentFrequencies (r := r) A => φ T = S)).card = 0 := by
      apply Finset.card_eq_zero.mpr
      ext T
      constructor
      · intro hT
        exact False.elim (hnonempty ⟨T, (Finset.mem_filter.mp hT).2⟩)
      · intro hT
        simp at hT
    rw [hempty]
    exact Nat.zero_le _

/--
The restricted hyperplane coefficient contribution has only the `A`-toggle
overcount.  Grouping ambient independent prefixes by their restricted
submodule-frequency tuple costs at most `2^r`.
-/
theorem sum_consIndependent_submoduleFourierCoeff_append_zero_sq_le_toggleFiber_mul_sum
    {r n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {B : Pairing V} (hB : PairingOrthogonal B) {A : V} (hA : A ≠ 0)
    (G : HVertex (Fin (r + n)) (orthogonalSubmodule B A) → ℝ) :
    (∑ T : consIndependentFrequencies (r := r) A,
        (submoduleFourierCoeff B (orthogonalSubmodule B A) G
          (Fin.append T.1 (fun _ : Fin n => 0))) ^ 2) ≤
      ((2 ^ r : ℕ) : ℝ) *
        ∑ S : Fin r → orthogonalSubmodule B A,
          (fourierCoeff (selfDualPairing (orthogonalSubmodule B A)) G
            (Fin.append S (fun _ : Fin n => 0))) ^ 2 := by
  classical
  let W : Submodule F2 V := orthogonalSubmodule B A
  let φ : consIndependentFrequencies (r := r) A → Fin r → W := fun T =>
    submoduleFrequencyTuple B W T.1
  let f : (Fin r → W) → ℝ := fun S =>
    (fourierCoeff (selfDualPairing W) G (Fin.append S (fun _ : Fin n => 0))) ^ 2
  have hfiberCard : ∀ S : Fin r → W,
      (Finset.univ.filter (fun T : consIndependentFrequencies (r := r) A => φ T = S)).card
        ≤ 2 ^ r := by
    intro S
    exact card_consIndependent_submoduleFrequencyTuple_fiber_le hB hA S
  calc
    (∑ T : consIndependentFrequencies (r := r) A,
        (submoduleFourierCoeff B (orthogonalSubmodule B A) G
          (Fin.append T.1 (fun _ : Fin n => 0))) ^ 2)
        = ∑ T : consIndependentFrequencies (r := r) A, f (φ T) := by
          apply Finset.sum_congr rfl
          intro T _
          dsimp [f, φ, W]
          rw [submoduleFourierCoeff_eq_fourierCoeff_selfDualPairing]
          rw [submoduleFrequencyTuple_append_zero]
    _ = ∑ S : Fin r → W,
          ∑ T : consIndependentFrequencies (r := r) A with φ T = S, f (φ T) := by
          exact (Finset.sum_fiberwise
            (s := (Finset.univ : Finset (consIndependentFrequencies (r := r) A)))
            (g := φ) (f := fun T => f (φ T))).symm
    _ = ∑ S : Fin r → W,
          ∑ T : consIndependentFrequencies (r := r) A with φ T = S, f S := by
          apply Finset.sum_congr rfl
          intro S _
          apply Finset.sum_congr rfl
          intro T hT
          rw [(Finset.mem_filter.mp hT).2]
    _ = ∑ S : Fin r → W,
          ((Finset.univ.filter
            (fun T : consIndependentFrequencies (r := r) A => φ T = S)).card : ℝ) *
              f S := by
          apply Finset.sum_congr rfl
          intro S _
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ S : Fin r → W, ((2 ^ r : ℕ) : ℝ) * f S := by
          apply Finset.sum_le_sum
          intro S _
          exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast hfiberCard S) (sq_nonneg _)
    _ = ((2 ^ r : ℕ) : ℝ) * ∑ S : Fin r → W, f S := by
          rw [Finset.mul_sum]

/--
Zoom-level form of the restricted hyperplane contribution.  On independent
ambient completions, the restricted hyperplane frequencies are independent, so
Lemma 3.18 converts the raw zero-tail restricted coefficients into coefficients
of the lower rank zoom level.
-/
theorem sum_consIndependent_submoduleFourierCoeff_append_zero_sq_le_toggleFiber_mul_zoomLevel_sum
    {r n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {B : Pairing V} (hB : PairingOrthogonal B) {A : V} (hA : A ≠ 0)
    {G : HVertex (Fin (r + n)) (orthogonalSubmodule B A) → ℝ}
    (hG : BasisInvariant G) :
    (∑ T : consIndependentFrequencies (r := r) A,
        (submoduleFourierCoeff B (orthogonalSubmodule B A) G
          (Fin.append T.1 (fun _ : Fin n => 0))) ^ 2) ≤
      ((2 ^ r : ℕ) : ℝ) *
        ∑ S : Fin r → orthogonalSubmodule B A,
          (fourierCoeff (selfDualPairing (orthogonalSubmodule B A))
            (zoomLevel r n G) S) ^ 2 := by
  classical
  let W : Submodule F2 V := orthogonalSubmodule B A
  let φ : consIndependentFrequencies (r := r) A → Fin r → W := fun T =>
    submoduleFrequencyTuple B W T.1
  let f : (Fin r → W) → ℝ := fun S =>
    (fourierCoeff (selfDualPairing W) (zoomLevel r n G) S) ^ 2
  have hfiberCard : ∀ S : Fin r → W,
      (Finset.univ.filter (fun T : consIndependentFrequencies (r := r) A => φ T = S)).card
        ≤ 2 ^ r := by
    intro S
    exact card_consIndependent_submoduleFrequencyTuple_fiber_le hB hA S
  calc
    (∑ T : consIndependentFrequencies (r := r) A,
        (submoduleFourierCoeff B (orthogonalSubmodule B A) G
          (Fin.append T.1 (fun _ : Fin n => 0))) ^ 2)
        = ∑ T : consIndependentFrequencies (r := r) A, f (φ T) := by
          apply Finset.sum_congr rfl
          intro T _
          dsimp [f, φ, W]
          rw [submoduleFourierCoeff_eq_fourierCoeff_selfDualPairing]
          rw [submoduleFrequencyTuple_append_zero]
          have hlin :
              LinearIndependent F2
                (submoduleFrequencyTuple B (orthogonalSubmodule B A) T.1) :=
            linearIndependent_submoduleFrequencyTuple_orthogonalSubmodule_of_linearIndependent_cons
              hB T.2
          have hcoeff :
              fourierCoeff (selfDualPairing W) (zoomLevel r n G)
                  (submoduleFrequencyTuple B W T.1) =
                fourierCoeff (selfDualPairing W) G
                  (Fin.append (submoduleFrequencyTuple B W T.1) (fun _ : Fin n => 0)) := by
            exact fourierCoeff_zoomLevel_eq_fourierCoeff_append_zero_of_linearIndependent
              (selfDualPairing W) (selfDualPairing_orthogonal W) hG hlin
          rw [← hcoeff]
    _ = ∑ S : Fin r → W,
          ∑ T : consIndependentFrequencies (r := r) A with φ T = S, f (φ T) := by
          exact (Finset.sum_fiberwise
            (s := (Finset.univ : Finset (consIndependentFrequencies (r := r) A)))
            (g := φ) (f := fun T => f (φ T))).symm
    _ = ∑ S : Fin r → W,
          ∑ T : consIndependentFrequencies (r := r) A with φ T = S, f S := by
          apply Finset.sum_congr rfl
          intro S _
          apply Finset.sum_congr rfl
          intro T hT
          rw [(Finset.mem_filter.mp hT).2]
    _ = ∑ S : Fin r → W,
          ((Finset.univ.filter
            (fun T : consIndependentFrequencies (r := r) A => φ T = S)).card : ℝ) *
              f S := by
          apply Finset.sum_congr rfl
          intro S _
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ S : Fin r → W, ((2 ^ r : ℕ) : ℝ) * f S := by
          apply Finset.sum_le_sum
          intro S _
          exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast hfiberCard S) (sq_nonneg _)
    _ = ((2 ^ r : ℕ) : ℝ) * ∑ S : Fin r → W, f S := by
          rw [Finset.mul_sum]

/--
Parseval form of the restricted hyperplane contribution: after grouping by
restricted submodule frequencies, the only remaining overcount is the
coordinatewise `A`-toggle fiber `2^r`.
-/
theorem sum_consIndependent_submoduleFourierCoeff_append_zero_sq_le_toggleFiber_mul_avg_sq
    {r n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {B : Pairing V} (hB : PairingOrthogonal B) {A : V} (hA : A ≠ 0)
    (G : HVertex (Fin (r + n)) (orthogonalSubmodule B A) → ℝ) :
    (∑ T : consIndependentFrequencies (r := r) A,
        (submoduleFourierCoeff B (orthogonalSubmodule B A) G
          (Fin.append T.1 (fun _ : Fin n => 0))) ^ 2) ≤
      ((2 ^ r : ℕ) : ℝ) *
        Probability.avg (fun x : HVertex (Fin (r + n)) (orthogonalSubmodule B A) => G x ^ 2) := by
  classical
  let W : Submodule F2 V := orthogonalSubmodule B A
  let submoduleSum : ℝ :=
    ∑ S : Fin r → W,
      (fourierCoeff (selfDualPairing W) G (Fin.append S (fun _ : Fin n => 0))) ^ 2
  have hfiber :
      (∑ T : consIndependentFrequencies (r := r) A,
          (submoduleFourierCoeff B W G (Fin.append T.1 (fun _ : Fin n => 0))) ^ 2) ≤
        ((2 ^ r : ℕ) : ℝ) * submoduleSum := by
    dsimp [submoduleSum, W]
    exact sum_consIndependent_submoduleFourierCoeff_append_zero_sq_le_toggleFiber_mul_sum
      hB hA G
  have hsubmodule :
      submoduleSum ≤
        Probability.avg (fun x : HVertex (Fin (r + n)) W => G x ^ 2) := by
    let embed : (Fin r → W) → Fin (r + n) → W := fun S =>
      Fin.append S (fun _ : Fin n => 0)
    have hinj : Function.Injective embed := by
      intro S T hST
      funext i
      simpa [embed] using congr_fun hST (Fin.castAdd n i)
    let coeffSq : (Fin (r + n) → W) → ℝ := fun R =>
      (fourierCoeff (selfDualPairing W) G R) ^ 2
    have hmap :
        submoduleSum = ∑ R ∈ (Finset.univ.map ⟨embed, hinj⟩), coeffSq R := by
      dsimp [submoduleSum, coeffSq, embed]
      simp
    have hfull :
        (∑ R : Fin (r + n) → W,
            (fourierCoeff (selfDualPairing W) G R) ^ 2) =
          Probability.avg (fun x : HVertex (Fin (r + n)) W => G x ^ 2) := by
      exact sum_fourierCoeff_sq_eq_avg_sq (selfDualPairing W)
        (selfDualPairing_orthogonal W) G
    calc
      submoduleSum
          = ∑ R ∈ (Finset.univ.map ⟨embed, hinj⟩), coeffSq R := hmap
      _ ≤ ∑ R : Fin (r + n) → W,
              (fourierCoeff (selfDualPairing W) G R) ^ 2 := by
            dsimp [coeffSq]
            exact Finset.sum_le_univ_sum_of_nonneg
              (s := (Finset.univ.map ⟨embed, hinj⟩))
              (f := fun R : Fin (r + n) → W =>
                (fourierCoeff (selfDualPairing W) G R) ^ 2)
              (fun R => sq_nonneg _)
      _ = Probability.avg (fun x : HVertex (Fin (r + n)) W => G x ^ 2) := hfull
  calc
    (∑ T : consIndependentFrequencies (r := r) A,
        (submoduleFourierCoeff B (orthogonalSubmodule B A) G
          (Fin.append T.1 (fun _ : Fin n => 0))) ^ 2)
        ≤ ((2 ^ r : ℕ) : ℝ) * submoduleSum := by
          exact hfiber
    _ ≤ ((2 ^ r : ℕ) : ℝ) *
        Probability.avg (fun x : HVertex (Fin (r + n)) (orthogonalSubmodule B A) => G x ^ 2) := by
          exact mul_le_mul_of_nonneg_left hsubmodule (by positivity)

/--
Square-sum version of the avoiding-subspace reindexing in TR18-006 Lemma 3.4.

The avoiding subspaces are exactly the prefix toggles `T_i + a_i A`, so their
coefficient square-sum can be written as an explicit sum over `a : F₂^r`.
-/
theorem sum_prefixAvoidingSubspaceFourierCoeff_sq_eq_prefixToggle
    {r n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (F : HVertex (Fin (r + n)) V → ℝ)
    {A : V} {T : Fin r → V} (hAT : LinearIndependent F2 (Fin.cons A T)) :
    (∑ D : prefixAvoidingSubspace A T,
        (prefixAvoidingSubspaceFourierCoeff B F A T hAT D) ^ 2) =
      ∑ a : Fin r → F2,
        (fourierCoeff B F
          (Fin.append (orthogonalToggleFrequency A T a) (fun _ : Fin n => 0))) ^ 2 := by
  classical
  let e := prefixToggleAvoidingSubspaceEquiv hAT
  let coeff : prefixAvoidingSubspace A T → ℝ :=
    prefixAvoidingSubspaceFourierCoeff B F A T hAT
  calc
    (∑ D : prefixAvoidingSubspace A T, coeff D ^ 2)
        = ∑ a : Fin r → F2, coeff (e a) ^ 2 := by
          exact (Equiv.sum_comp e (fun D => coeff D ^ 2)).symm
    _ = ∑ a : Fin r → F2,
          (fourierCoeff B F
            (Fin.append (orthogonalToggleFrequency A T a) (fun _ : Fin n => 0))) ^ 2 := by
          apply Finset.sum_congr rfl
          intro a _
          dsimp [coeff, e, prefixAvoidingSubspaceFourierCoeff]
          rw [Equiv.symm_apply_apply]

/-- Prefix-toggling by the same coefficient vector twice returns the original tuple. -/
theorem orthogonalToggleFrequency_involutive {r : ℕ} {V : Type u}
    [AddCommGroup V] [Module F2 V] (A : V) (T : Fin r → V) (a : Fin r → F2) :
    orthogonalToggleFrequency A (orthogonalToggleFrequency A T a) a = T := by
  ext i
  unfold orthogonalToggleFrequency
  rcases f2_eq_zero_or_one (a i) with hzero | hone
  · simp [hzero]
  · rw [hone]
    simp only [one_smul]
    rw [add_assoc, add_self_eq_zero_of_f2 A, add_zero]

/--
For a fixed toggle vector, prefix toggling permutes the independent completions
of the fixed first frequency.
-/
def consIndependentFrequenciesToggleEquiv {r : ℕ} {V : Type u}
    [Fintype V] [AddCommGroup V] [Module F2 V]
    (A : V) (a : Fin r → F2) :
    consIndependentFrequencies (r := r) A ≃ consIndependentFrequencies (r := r) A where
  toFun T :=
    ⟨orthogonalToggleFrequency A T.1 a,
      linearIndependent_cons_orthogonalToggleFrequency_of_linearIndependent_cons T.2 a⟩
  invFun T :=
    ⟨orthogonalToggleFrequency A T.1 a,
      linearIndependent_cons_orthogonalToggleFrequency_of_linearIndependent_cons T.2 a⟩
  left_inv T := by
    apply Subtype.ext
    exact orthogonalToggleFrequency_involutive A T.1 a
  right_inv T := by
    apply Subtype.ext
    exact orthogonalToggleFrequency_involutive A T.1 a

/-- A fixed prefix toggle leaves sums over independent completions unchanged. -/
theorem sum_consIndependentFrequencies_prefixToggle_eq {r : ℕ} {V : Type u}
    [Fintype V] [AddCommGroup V] [Module F2 V]
    {A : V} (a : Fin r → F2) (g : (Fin r → V) → ℝ) :
    (∑ T : consIndependentFrequencies (r := r) A,
        g (orthogonalToggleFrequency A T.1 a)) =
      ∑ T : consIndependentFrequencies (r := r) A, g T.1 := by
  classical
  let e := consIndependentFrequenciesToggleEquiv A a
  convert Equiv.sum_comp e
    (fun T : consIndependentFrequencies (r := r) A => g T.1) using 1
  congr 1

/--
Summing over all prefix toggles multiplies a completion-sum by `2^r`.
This is the finite counting identity behind the avoiding-term contribution in
TR18-006 Lemma 3.19.
-/
theorem sum_consIndependentFrequencies_sum_prefixToggle_eq_card_mul
    {r : ℕ} {V : Type u} [Fintype V] [AddCommGroup V] [Module F2 V]
    {A : V} (g : (Fin r → V) → ℝ) :
    (∑ T : consIndependentFrequencies (r := r) A,
        ∑ a : Fin r → F2, g (orthogonalToggleFrequency A T.1 a)) =
      ((2 ^ r : ℕ) : ℝ) *
        ∑ T : consIndependentFrequencies (r := r) A, g T.1 := by
  classical
  calc
    (∑ T : consIndependentFrequencies (r := r) A,
        ∑ a : Fin r → F2, g (orthogonalToggleFrequency A T.1 a))
        = ∑ a : Fin r → F2,
            ∑ T : consIndependentFrequencies (r := r) A,
              g (orthogonalToggleFrequency A T.1 a) := by
          rw [Finset.sum_comm]
    _ = ∑ a : Fin r → F2,
          ∑ T : consIndependentFrequencies (r := r) A, g T.1 := by
          apply Finset.sum_congr rfl
          intro a _
          exact sum_consIndependentFrequencies_prefixToggle_eq a g
    _ = ((Fintype.card (Fin r → F2) : ℝ) *
          ∑ T : consIndependentFrequencies (r := r) A, g T.1) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    _ = ((2 ^ r : ℕ) : ℝ) *
          ∑ T : consIndependentFrequencies (r := r) A, g T.1 := by
          rw [card_fin_fun_f2]

/-- Independent completions after fixing a first character and a further prefix. -/
def fixedPrefixIndependentCompletions {p q : ℕ} {V : Type u}
    [AddCommGroup V] [Module F2 V] (A : V) (P : Fin p → V) :=
  {T : Fin q → V // LinearIndependent F2 (Fin.cons A (Fin.append P T))}

/-- Independent completions after fixing an arbitrary prefix. -/
def prefixIndependentCompletions {p q : ℕ} {V : Type u}
    [AddCommGroup V] [Module F2 V] (P : Fin p → V) :=
  {T : Fin q → V // LinearIndependent F2 (Fin.append P T)}

noncomputable instance instFintypeFixedPrefixIndependentCompletions
    {p q : ℕ} {V : Type u} [Fintype V] [AddCommGroup V] [Module F2 V]
    (A : V) (P : Fin p → V) :
    Fintype (fixedPrefixIndependentCompletions (q := q) A P) := by
  classical
  letI : DecidablePred (fun T : Fin q → V =>
      LinearIndependent F2 (Fin.cons A (Fin.append P T))) := Classical.decPred _
  exact Subtype.fintype _

noncomputable instance instFintypePrefixIndependentCompletions
    {p q : ℕ} {V : Type u} [Fintype V] [AddCommGroup V] [Module F2 V]
    (P : Fin p → V) :
    Fintype (prefixIndependentCompletions (q := q) P) := by
  classical
  letI : DecidablePred (fun T : Fin q → V =>
      LinearIndependent F2 (Fin.append P T)) := Classical.decPred _
  exact Subtype.fintype _

/-- Toggling a block append splits into toggling the prefix and tail blocks. -/
theorem orthogonalToggleFrequency_append {p q : ℕ} {V : Type u}
    [AddCommGroup V] [Module F2 V] (A : V) (P : Fin p → V) (T : Fin q → V)
    (a : Fin (p + q) → F2) :
    orthogonalToggleFrequency A (Fin.append P T) a =
      Fin.append
        (orthogonalToggleFrequency A P (prefixPart p q a))
        (orthogonalToggleFrequency A T (tailPart p q a)) := by
  ext i
  refine Fin.addCases (m := p) (n := q) (fun j => ?_) (fun j => ?_) i
  · simp [orthogonalToggleFrequency, prefixPart]
  · simp [orthogonalToggleFrequency, tailPart]

/--
Toggling all non-first characters of a fixed-prefix independent tuple preserves
independence, with the prefix and completion toggled separately.
-/
theorem linearIndependent_cons_append_orthogonalToggleFrequency
    {p q : ℕ} {V : Type u} [Fintype V] [AddCommGroup V] [Module F2 V]
    {A : V} {P : Fin p → V} {T : Fin q → V}
    (hAPT : LinearIndependent F2 (Fin.cons A (Fin.append P T)))
    (a : Fin (p + q) → F2) :
    LinearIndependent F2
      (Fin.cons A
        (Fin.append
          (orthogonalToggleFrequency A P (prefixPart p q a))
          (orthogonalToggleFrequency A T (tailPart p q a)))) := by
  have htoggle :=
    linearIndependent_cons_orthogonalToggleFrequency_of_linearIndependent_cons hAPT a
  rwa [orthogonalToggleFrequency_append] at htoggle

/--
If `(A,P,T)` is independent in the ambient space, then the restricted
frequencies `(P,T)` are independent on the orthogonal hyperplane `W_A`.
-/
theorem linearIndependent_submoduleFrequencyTuple_append_of_linearIndependent_cons
    {p q : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {B : Pairing V} (hB : PairingOrthogonal B)
    {A : V} {P : Fin p → V} {T : Fin q → V}
    (hAPT : LinearIndependent F2 (Fin.cons A (Fin.append P T))) :
    LinearIndependent F2
      (Fin.append
        (submoduleFrequencyTuple B (orthogonalSubmodule B A) P)
        (submoduleFrequencyTuple B (orthogonalSubmodule B A) T)) := by
  have hlin :=
    linearIndependent_submoduleFrequencyTuple_orthogonalSubmodule_of_linearIndependent_cons
      hB hAPT
  rwa [submoduleFrequencyTuple_append] at hlin

/--
Fibers of the restricted-frequency map on fixed-prefix completions have size at
most `2^q`; only the `q` free completion coordinates may toggle by `A`.
-/
theorem card_fixedPrefixIndependentCompletions_submoduleFrequencyTuple_fiber_le
    {p q : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {B : Pairing V} (hB : PairingOrthogonal B) {A : V} (hA : A ≠ 0)
    (P : Fin p → V) (S : Fin q → orthogonalSubmodule B A) :
    (Finset.univ.filter (fun T : fixedPrefixIndependentCompletions (q := q) A P =>
        submoduleFrequencyTuple B (orthogonalSubmodule B A) T.1 = S)).card ≤ 2 ^ q := by
  classical
  let W : Submodule F2 V := orthogonalSubmodule B A
  let φ : fixedPrefixIndependentCompletions (q := q) A P → Fin q → W := fun T =>
    submoduleFrequencyTuple B W T.1
  change (Finset.univ.filter (fun T : fixedPrefixIndependentCompletions (q := q) A P =>
      φ T = S)).card ≤ 2 ^ q
  by_cases hnonempty : ∃ T : fixedPrefixIndependentCompletions (q := q) A P, φ T = S
  · rcases hnonempty with ⟨T0, hT0⟩
    let Pre := {T : fixedPrefixIndependentCompletions (q := q) A P // φ T = S}
    let Fiber := submoduleFrequencyTupleFiber B A T0.1
    let : Fintype Fiber := submoduleFrequencyTupleFiberFintype hB hA T0.1
    have hpre_card :
        (Finset.univ.filter
            (fun T : fixedPrefixIndependentCompletions (q := q) A P => φ T = S)).card =
          Fintype.card Pre := by
      dsimp [Pre]
      rw [Fintype.card_subtype]
    have hinj : Function.Injective (fun T : Pre => (⟨T.1.1, by
        have hTS : submoduleFrequencyTuple B W T.1.1 = S := T.2
        have hT0S : submoduleFrequencyTuple B W T0.1 = S := hT0
        exact hTS.trans hT0S.symm⟩ : Fiber)) := by
      intro T U hTU
      have hval : (⟨T.1.1, by
          have hTS : submoduleFrequencyTuple B W T.1.1 = S := T.2
          have hT0S : submoduleFrequencyTuple B W T0.1 = S := hT0
          exact hTS.trans hT0S.symm⟩ : Fiber).1 =
          (⟨U.1.1, by
            have hUS : submoduleFrequencyTuple B W U.1.1 = S := U.2
            have hT0S : submoduleFrequencyTuple B W T0.1 = S := hT0
            exact hUS.trans hT0S.symm⟩ : Fiber).1 :=
        congrArg (fun X : Fiber => X.1) hTU
      apply Subtype.ext
      exact Subtype.ext hval
    calc
      (Finset.univ.filter
          (fun T : fixedPrefixIndependentCompletions (q := q) A P => φ T = S)).card
          = Fintype.card Pre := hpre_card
      _ ≤ Fintype.card Fiber := Fintype.card_le_of_injective _ hinj
      _ = 2 ^ q := by
            dsimp [Fiber]
            rw [card_submoduleFrequencyTuple_orthogonalSubmodule_fiber hB hA T0.1]
            simp
  · have hempty :
        (Finset.univ.filter
            (fun T : fixedPrefixIndependentCompletions (q := q) A P => φ T = S)).card =
          0 := by
      apply Finset.card_eq_zero.mpr
      ext T
      constructor
      · intro hT
        exact False.elim (hnonempty ⟨T, (Finset.mem_filter.mp hT).2⟩)
      · intro hT
        simp at hT
    rw [hempty]
    exact Nat.zero_le _

/--
Fixed-prefix form of the restricted hyperplane contribution: grouping by
restricted submodule frequencies costs only the `A`-toggle fiber over the free
completion coordinates.
-/
theorem sum_fixedPrefixIndependentCompletions_submoduleFourierCoeff_sq_le_toggleFiber_mul_sum
    {p q n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {B : Pairing V} (hB : PairingOrthogonal B) {A : V} (hA : A ≠ 0)
    (P : Fin p → V)
    (G : HVertex (Fin ((p + q) + n)) (orthogonalSubmodule B A) → ℝ) :
    (∑ T : fixedPrefixIndependentCompletions (q := q) A P,
        (submoduleFourierCoeff B (orthogonalSubmodule B A) G
          (Fin.append (Fin.append P T.1) (fun _ : Fin n => 0))) ^ 2) ≤
      ((2 ^ q : ℕ) : ℝ) *
        ∑ S : prefixIndependentCompletions (q := q)
            (submoduleFrequencyTuple B (orthogonalSubmodule B A) P),
          (fourierCoeff (selfDualPairing (orthogonalSubmodule B A)) G
            (Fin.append
              (Fin.append
                (submoduleFrequencyTuple B (orthogonalSubmodule B A) P) S.1)
              (fun _ : Fin n => 0))) ^ 2 := by
  classical
  let W : Submodule F2 V := orthogonalSubmodule B A
  let Psub : Fin p → W := submoduleFrequencyTuple B W P
  let φ : fixedPrefixIndependentCompletions (q := q) A P →
      prefixIndependentCompletions (q := q) Psub := fun T =>
    ⟨submoduleFrequencyTuple B W T.1, by
      dsimp [Psub, W]
      exact linearIndependent_submoduleFrequencyTuple_append_of_linearIndependent_cons hB T.2⟩
  let f : prefixIndependentCompletions (q := q) Psub → ℝ := fun S =>
    (fourierCoeff (selfDualPairing W) G
      (Fin.append (Fin.append Psub S.1) (fun _ : Fin n => 0))) ^ 2
  have hfiberCard : ∀ S : prefixIndependentCompletions (q := q) Psub,
      (Finset.univ.filter
        (fun T : fixedPrefixIndependentCompletions (q := q) A P => φ T = S)).card ≤
        2 ^ q := by
    intro S
    have hfilter :
        Finset.univ.filter
            (fun T : fixedPrefixIndependentCompletions (q := q) A P => φ T = S) =
          Finset.univ.filter
            (fun T : fixedPrefixIndependentCompletions (q := q) A P =>
              submoduleFrequencyTuple B W T.1 = S.1) := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hT
        exact congrArg Subtype.val hT
      · intro hT
        apply Subtype.ext
        exact hT
    rw [hfilter]
    exact card_fixedPrefixIndependentCompletions_submoduleFrequencyTuple_fiber_le
      hB hA P S.1
  calc
    (∑ T : fixedPrefixIndependentCompletions (q := q) A P,
        (submoduleFourierCoeff B (orthogonalSubmodule B A) G
          (Fin.append (Fin.append P T.1) (fun _ : Fin n => 0))) ^ 2)
        = ∑ T : fixedPrefixIndependentCompletions (q := q) A P, f (φ T) := by
          apply Finset.sum_congr rfl
          intro T _
          dsimp [f, φ, Psub, W]
          rw [submoduleFourierCoeff_eq_fourierCoeff_selfDualPairing]
          rw [submoduleFrequencyTuple_append_zero]
          rw [submoduleFrequencyTuple_append]
    _ = ∑ S : prefixIndependentCompletions (q := q) Psub,
          ∑ T : fixedPrefixIndependentCompletions (q := q) A P with φ T = S,
            f (φ T) := by
          exact (Finset.sum_fiberwise
            (s := (Finset.univ : Finset (fixedPrefixIndependentCompletions (q := q) A P)))
            (g := φ) (f := fun T => f (φ T))).symm
    _ = ∑ S : prefixIndependentCompletions (q := q) Psub,
          ∑ T : fixedPrefixIndependentCompletions (q := q) A P with φ T = S, f S := by
          apply Finset.sum_congr rfl
          intro S _
          apply Finset.sum_congr rfl
          intro T hT
          rw [(Finset.mem_filter.mp hT).2]
    _ = ∑ S : prefixIndependentCompletions (q := q) Psub,
          ((Finset.univ.filter
            (fun T : fixedPrefixIndependentCompletions (q := q) A P => φ T = S)).card :
              ℝ) * f S := by
          apply Finset.sum_congr rfl
          intro S _
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ S : prefixIndependentCompletions (q := q) Psub, ((2 ^ q : ℕ) : ℝ) * f S := by
          apply Finset.sum_le_sum
          intro S _
          exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast hfiberCard S) (sq_nonneg _)
    _ = ((2 ^ q : ℕ) : ℝ) *
        ∑ S : prefixIndependentCompletions (q := q) Psub, f S := by
          rw [Finset.mul_sum]

/--
Zoom-level form of the fixed-prefix restricted hyperplane contribution.
Independence of the restricted prefix-completion tuple converts the raw
zero-tail coefficients into coefficients of the lower zoom level.
-/
theorem
    sum_fixedPrefixIndependentCompletions_submoduleFourierCoeff_sq_le_toggleFiber_mul_zoomLevel
    {p q n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {B : Pairing V} (hB : PairingOrthogonal B) {A : V} (hA : A ≠ 0)
    (P : Fin p → V)
    {G : HVertex (Fin ((p + q) + n)) (orthogonalSubmodule B A) → ℝ}
    (hG : BasisInvariant G) :
    (∑ T : fixedPrefixIndependentCompletions (q := q) A P,
        (submoduleFourierCoeff B (orthogonalSubmodule B A) G
          (Fin.append (Fin.append P T.1) (fun _ : Fin n => 0))) ^ 2) ≤
      ((2 ^ q : ℕ) : ℝ) *
        ∑ S : prefixIndependentCompletions (q := q)
            (submoduleFrequencyTuple B (orthogonalSubmodule B A) P),
          (fourierCoeff (selfDualPairing (orthogonalSubmodule B A))
            (zoomLevel (p + q) n G)
            (Fin.append
              (submoduleFrequencyTuple B (orthogonalSubmodule B A) P) S.1)) ^ 2 := by
  classical
  let W : Submodule F2 V := orthogonalSubmodule B A
  let Psub : Fin p → W := submoduleFrequencyTuple B W P
  let rawSum : ℝ :=
    ∑ S : prefixIndependentCompletions (q := q) Psub,
      (fourierCoeff (selfDualPairing W) G
        (Fin.append (Fin.append Psub S.1) (fun _ : Fin n => 0))) ^ 2
  let zoomSum : ℝ :=
    ∑ S : prefixIndependentCompletions (q := q) Psub,
      (fourierCoeff (selfDualPairing W) (zoomLevel (p + q) n G)
        (Fin.append Psub S.1)) ^ 2
  have hbase :=
    sum_fixedPrefixIndependentCompletions_submoduleFourierCoeff_sq_le_toggleFiber_mul_sum
      hB hA P G
  have hsum : rawSum = zoomSum := by
    dsimp [rawSum, zoomSum]
    apply Finset.sum_congr rfl
    intro S _
    have hcoeff :
        fourierCoeff (selfDualPairing W) (zoomLevel (p + q) n G)
            (Fin.append Psub S.1) =
          fourierCoeff (selfDualPairing W) G
            (Fin.append (Fin.append Psub S.1) (fun _ : Fin n => 0)) := by
      exact fourierCoeff_zoomLevel_eq_fourierCoeff_append_zero_of_linearIndependent
        (selfDualPairing W) (selfDualPairing_orthogonal W) hG S.2
    rw [← hcoeff]
  change
    (∑ T : fixedPrefixIndependentCompletions (q := q) A P,
        (submoduleFourierCoeff B W G
          (Fin.append (Fin.append P T.1) (fun _ : Fin n => 0))) ^ 2) ≤
      ((2 ^ q : ℕ) : ℝ) * zoomSum
  rw [← hsum]
  exact hbase

/--
For fixed toggle bits, tail toggling is a bijection from completions of the
original fixed prefix to completions of the toggled fixed prefix.
-/
def fixedPrefixIndependentCompletionsToggleEquiv
    {p q : ℕ} {V : Type u} [Fintype V] [AddCommGroup V] [Module F2 V]
    (A : V) (P : Fin p → V) (a : Fin (p + q) → F2) :
    fixedPrefixIndependentCompletions (q := q) A P ≃
      fixedPrefixIndependentCompletions (q := q) A
        (orthogonalToggleFrequency A P (prefixPart p q a)) where
  toFun T :=
    ⟨orthogonalToggleFrequency A T.1 (tailPart p q a),
      linearIndependent_cons_append_orthogonalToggleFrequency T.2 a⟩
  invFun T :=
    ⟨orthogonalToggleFrequency A T.1 (tailPart p q a), by
      have htoggle :=
        linearIndependent_cons_append_orthogonalToggleFrequency
          (P := orthogonalToggleFrequency A P (prefixPart p q a)) T.2 a
      rw [orthogonalToggleFrequency_involutive A P (prefixPart p q a)] at htoggle
      exact htoggle⟩
  left_inv T := by
    apply Subtype.ext
    exact orthogonalToggleFrequency_involutive A T.1 (tailPart p q a)
  right_inv T := by
    apply Subtype.ext
    exact orthogonalToggleFrequency_involutive A T.1 (tailPart p q a)

/--
A fixed full toggle vector leaves completion sums unchanged, provided the fixed
prefix is toggled at the same time.  This is the prefix-preserving change of
variables needed in the `j ≥ 2` part of TR18-006 Lemma 3.19.
-/
theorem sum_fixedPrefixIndependentCompletions_tailToggle_eq
    {p q : ℕ} {V : Type u} [Fintype V] [AddCommGroup V] [Module F2 V]
    {A : V} (P : Fin p → V) (a : Fin (p + q) → F2) (g : (Fin q → V) → ℝ) :
    (∑ T : fixedPrefixIndependentCompletions (q := q) A P,
        g (orthogonalToggleFrequency A T.1 (tailPart p q a))) =
      ∑ T : fixedPrefixIndependentCompletions (q := q) A
          (orthogonalToggleFrequency A P (prefixPart p q a)),
        g T.1 := by
  classical
  let e := fixedPrefixIndependentCompletionsToggleEquiv A P a
  convert Equiv.sum_comp e
    (fun T : fixedPrefixIndependentCompletions (q := q) A
      (orthogonalToggleFrequency A P (prefixPart p q a)) => g T.1) using 1
  congr 1

/--
Split-toggle sum identity preserving the remaining fixed prefix.  The tail
toggle bits only contribute the multiplicity `2^q`; the prefix toggle bits
produce the paper's shifted fixed characters `P_i + b_i A`.
-/
theorem sum_fixedPrefixIndependentCompletions_sum_splitToggle_eq_card_mul
    {p q : ℕ} {V : Type u} [Fintype V] [AddCommGroup V] [Module F2 V]
    {A : V} (P : Fin p → V) (g : (Fin (p + q) → V) → ℝ) :
    (∑ T : fixedPrefixIndependentCompletions (q := q) A P,
        ∑ b : Fin p → F2, ∑ c : Fin q → F2,
          g (Fin.append
            (orthogonalToggleFrequency A P b)
            (orthogonalToggleFrequency A T.1 c))) =
      ((2 ^ q : ℕ) : ℝ) *
        ∑ b : Fin p → F2,
          ∑ T : fixedPrefixIndependentCompletions (q := q) A
              (orthogonalToggleFrequency A P b),
            g (Fin.append (orthogonalToggleFrequency A P b) T.1) := by
  classical
  calc
    (∑ T : fixedPrefixIndependentCompletions (q := q) A P,
        ∑ b : Fin p → F2, ∑ c : Fin q → F2,
          g (Fin.append
            (orthogonalToggleFrequency A P b)
            (orthogonalToggleFrequency A T.1 c)))
        = ∑ b : Fin p → F2, ∑ c : Fin q → F2,
            ∑ T : fixedPrefixIndependentCompletions (q := q) A P,
              g (Fin.append
                (orthogonalToggleFrequency A P b)
                (orthogonalToggleFrequency A T.1 c)) := by
          rw [Finset.sum_comm]
          congr 1
          funext b
          rw [Finset.sum_comm]
    _ = ∑ b : Fin p → F2, ∑ c : Fin q → F2,
          ∑ T : fixedPrefixIndependentCompletions (q := q) A
              (orthogonalToggleFrequency A P b),
            g (Fin.append (orthogonalToggleFrequency A P b) T.1) := by
          apply Finset.sum_congr rfl
          intro b _
          apply Finset.sum_congr rfl
          intro c _
          have hprefix :
              orthogonalToggleFrequency A P (prefixPart p q (Fin.append b c)) =
                orthogonalToggleFrequency A P b := by
            rw [prefixPart_append]
          have htail : tailPart p q (Fin.append b c) = c := by
            rw [tailPart_append]
          have hsum :=
            sum_fixedPrefixIndependentCompletions_tailToggle_eq
              (A := A) P (Fin.append b c)
              (fun T : Fin q → V =>
                g (Fin.append (orthogonalToggleFrequency A P b) T))
          rw [htail, hprefix] at hsum
          exact hsum
    _ = ∑ b : Fin p → F2,
          ((2 ^ q : ℕ) : ℝ) *
            ∑ T : fixedPrefixIndependentCompletions (q := q) A
                (orthogonalToggleFrequency A P b),
              g (Fin.append (orthogonalToggleFrequency A P b) T.1) := by
          apply Finset.sum_congr rfl
          intro b _
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, card_fin_fun_f2]
    _ = ((2 ^ q : ℕ) : ℝ) *
        ∑ b : Fin p → F2,
          ∑ T : fixedPrefixIndependentCompletions (q := q) A
              (orthogonalToggleFrequency A P b),
            g (Fin.append (orthogonalToggleFrequency A P b) T.1) := by
          rw [Finset.mul_sum]

/--
Full-toggle form of the fixed-prefix reindexing identity.  This is the same
change of variables as
`sum_fixedPrefixIndependentCompletions_sum_splitToggle_eq_card_mul`, but stated
with the original coefficient vector on the appended block.
-/
theorem sum_fixedPrefixIndependentCompletions_sum_toggle_eq_card_mul
    {p q : ℕ} {V : Type u} [Fintype V] [AddCommGroup V] [Module F2 V]
    {A : V} (P : Fin p → V) (g : (Fin (p + q) → V) → ℝ) :
    (∑ T : fixedPrefixIndependentCompletions (q := q) A P,
        ∑ a : Fin (p + q) → F2,
          g (orthogonalToggleFrequency A (Fin.append P T.1) a)) =
      ((2 ^ q : ℕ) : ℝ) *
        ∑ b : Fin p → F2,
          ∑ T : fixedPrefixIndependentCompletions (q := q) A
              (orthogonalToggleFrequency A P b),
            g (Fin.append (orthogonalToggleFrequency A P b) T.1) := by
  classical
  have hsplit :
      (∑ T : fixedPrefixIndependentCompletions (q := q) A P,
          ∑ a : Fin (p + q) → F2,
            g (orthogonalToggleFrequency A (Fin.append P T.1) a)) =
        ∑ T : fixedPrefixIndependentCompletions (q := q) A P,
          ∑ b : Fin p → F2, ∑ c : Fin q → F2,
            g (Fin.append
              (orthogonalToggleFrequency A P b)
              (orthogonalToggleFrequency A T.1 c)) := by
    apply Finset.sum_congr rfl
    intro T _
    let f : (Fin (p + q) → F2) → ℝ := fun a =>
      g (orthogonalToggleFrequency A (Fin.append P T.1) a)
    calc
      (∑ a : Fin (p + q) → F2, g (orthogonalToggleFrequency A (Fin.append P T.1) a))
          = ∑ a : Fin (p + q) → F2, f a := by
            rfl
      _ = ∑ bc : (Fin p → F2) × (Fin q → F2), f (Fin.append bc.1 bc.2) := by
            exact (Equiv.sum_comp (coefficientSplitEquiv p q).symm f).symm
      _ = ∑ b : Fin p → F2, ∑ c : Fin q → F2,
          g (Fin.append
            (orthogonalToggleFrequency A P b)
            (orthogonalToggleFrequency A T.1 c)) := by
            rw [Fintype.sum_prod_type]
            apply Finset.sum_congr rfl
            intro b _
            apply Finset.sum_congr rfl
            intro c _
            dsimp [f]
            rw [orthogonalToggleFrequency_append]
            simp
  rw [hsplit]
  exact sum_fixedPrefixIndependentCompletions_sum_splitToggle_eq_card_mul P g

/--
Avoiding-subspace square sums with a fixed prefix reindex to the paper's
shifted fixed characters.  The tail-toggle bits only create the multiplicity
`2^q`, while the prefix-toggle bits replace `P` by `P_i + b_i A`.
-/
theorem sum_fixedPrefixIndependentCompletions_prefixAvoidingSubspace_sq_eq_card_mul
    {p q n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (F : HVertex (Fin ((p + q) + n)) V → ℝ)
    {A : V} (P : Fin p → V) :
    (∑ T : fixedPrefixIndependentCompletions (q := q) A P,
        ∑ D : prefixAvoidingSubspace A (Fin.append P T.1),
          (prefixAvoidingSubspaceFourierCoeff B F A (Fin.append P T.1) T.2 D) ^ 2) =
      ((2 ^ q : ℕ) : ℝ) *
        ∑ b : Fin p → F2,
          ∑ T : fixedPrefixIndependentCompletions (q := q) A
              (orthogonalToggleFrequency A P b),
            (fourierCoeff B F
              (Fin.append (Fin.append (orthogonalToggleFrequency A P b) T.1)
                (fun _ : Fin n => 0))) ^ 2 := by
  classical
  let g : (Fin (p + q) → V) → ℝ := fun S =>
    (fourierCoeff B F (Fin.append S (fun _ : Fin n => 0))) ^ 2
  have hrewrite :
      (∑ T : fixedPrefixIndependentCompletions (q := q) A P,
          ∑ D : prefixAvoidingSubspace A (Fin.append P T.1),
            (prefixAvoidingSubspaceFourierCoeff B F A (Fin.append P T.1) T.2 D) ^ 2) =
        ∑ T : fixedPrefixIndependentCompletions (q := q) A P,
          ∑ a : Fin (p + q) → F2,
            g (orthogonalToggleFrequency A (Fin.append P T.1) a) := by
    apply Finset.sum_congr rfl
    intro T _
    dsimp [g]
    exact sum_prefixAvoidingSubspaceFourierCoeff_sq_eq_prefixToggle B F T.2
  rw [hrewrite]
  exact sum_fixedPrefixIndependentCompletions_sum_toggle_eq_card_mul P g

/--
Fixed-prefix summed square bound from TR18-006 Lemma 3.4.  The restricted
hyperplane term is left in fixed-prefix form, while the avoiding term is
already reindexed as shifted fixed characters.
-/
theorem sum_fixedPrefixIndependentCompletions_single_tail_sq_le_crude_avoiding
    {p q n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {B : Pairing V} (hB : PairingOrthogonal B)
    {A : V} {F : HVertex (Fin ((p + q) + n)) V → ℝ} (hF : BasisInvariant F)
    (P : Fin p → V) (target : Fin n) (hn : 0 < n) :
    (∑ T : fixedPrefixIndependentCompletions (q := q) A P,
        (fourierCoeff B F (Fin.append (Fin.append P T.1) (Pi.single target A))) ^ 2) ≤
      zoomOutCrudeFactor (p + q) n *
        ((∑ T : fixedPrefixIndependentCompletions (q := q) A P,
            (submoduleFourierCoeff B (orthogonalSubmodule B A)
                (submoduleTupleRestriction F (orthogonalSubmodule B A))
                (Fin.append (Fin.append P T.1) (fun _ : Fin n => 0))) ^ 2) +
          ((2 ^ q : ℕ) : ℝ) *
            ∑ b : Fin p → F2,
              ∑ T : fixedPrefixIndependentCompletions (q := q) A
                  (orthogonalToggleFrequency A P b),
                (fourierCoeff B F
                  (Fin.append (Fin.append (orthogonalToggleFrequency A P b) T.1)
                    (fun _ : Fin n => 0))) ^ 2) := by
  classical
  let restrictedSum : ℝ :=
    ∑ T : fixedPrefixIndependentCompletions (q := q) A P,
      (submoduleFourierCoeff B (orthogonalSubmodule B A)
          (submoduleTupleRestriction F (orthogonalSubmodule B A))
          (Fin.append (Fin.append P T.1) (fun _ : Fin n => 0))) ^ 2
  let avoidingSum : ℝ :=
    ∑ T : fixedPrefixIndependentCompletions (q := q) A P,
      ∑ D : prefixAvoidingSubspace A (Fin.append P T.1),
        (prefixAvoidingSubspaceFourierCoeff B F A (Fin.append P T.1) T.2 D) ^ 2
  have hbase :
      (∑ T : fixedPrefixIndependentCompletions (q := q) A P,
          (fourierCoeff B F
            (Fin.append (Fin.append P T.1) (Pi.single target A))) ^ 2) ≤
        zoomOutCrudeFactor (p + q) n * (restrictedSum + avoidingSum) := by
    calc
      (∑ T : fixedPrefixIndependentCompletions (q := q) A P,
          (fourierCoeff B F
            (Fin.append (Fin.append P T.1) (Pi.single target A))) ^ 2)
          ≤ ∑ T : fixedPrefixIndependentCompletions (q := q) A P,
              zoomOutCrudeFactor (p + q) n *
                ((submoduleFourierCoeff B (orthogonalSubmodule B A)
                    (submoduleTupleRestriction F (orthogonalSubmodule B A))
                    (Fin.append (Fin.append P T.1) (fun _ : Fin n => 0))) ^ 2 +
                  ∑ D : prefixAvoidingSubspace A (Fin.append P T.1),
                    (prefixAvoidingSubspaceFourierCoeff B F A
                      (Fin.append P T.1) T.2 D) ^ 2) := by
            exact Finset.sum_le_sum fun T _ => by
              dsimp [zoomOutCrudeFactor]
              exact fourierCoeff_single_tail_sq_le_crude hB T.2 hF target hn
      _ = zoomOutCrudeFactor (p + q) n * (restrictedSum + avoidingSum) := by
            rw [← Finset.mul_sum]
            congr 1
            dsimp [restrictedSum, avoidingSum]
            rw [Finset.sum_add_distrib]
  have havoiding :
      avoidingSum =
        ((2 ^ q : ℕ) : ℝ) *
          ∑ b : Fin p → F2,
            ∑ T : fixedPrefixIndependentCompletions (q := q) A
                (orthogonalToggleFrequency A P b),
              (fourierCoeff B F
                (Fin.append (Fin.append (orthogonalToggleFrequency A P b) T.1)
                  (fun _ : Fin n => 0))) ^ 2 := by
    dsimp [avoidingSum]
    exact sum_fixedPrefixIndependentCompletions_prefixAvoidingSubspace_sq_eq_card_mul B F P
  rw [havoiding] at hbase
  exact hbase

/--
Fixed-prefix square bound for the induction step of TR18-006 Lemma 3.19. The restricted
hyperplane contribution is expressed as a lower-rank zoom-level fixed-prefix sum, and the
avoiding contribution remains the shifted-character sum from Lemma 3.15.
-/
theorem sum_fixedPrefixIndependentCompletions_single_tail_sq_le_crude_induction
    {p q n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {B : Pairing V} (hB : PairingOrthogonal B)
    {A : V} (hA : A ≠ 0) {F : HVertex (Fin ((p + q) + n)) V → ℝ}
    (hF : BasisInvariant F) (P : Fin p → V) (target : Fin n) (hn : 0 < n) :
    (∑ T : fixedPrefixIndependentCompletions (q := q) A P,
        (fourierCoeff B F (Fin.append (Fin.append P T.1) (Pi.single target A))) ^ 2) ≤
      zoomOutCrudeFactor (p + q) n *
        (((2 ^ q : ℕ) : ℝ) *
            ∑ S : prefixIndependentCompletions (q := q)
                (submoduleFrequencyTuple B (orthogonalSubmodule B A) P),
              (fourierCoeff (selfDualPairing (orthogonalSubmodule B A))
                (zoomLevel (p + q) n
                  (submoduleTupleRestriction F (orthogonalSubmodule B A)))
                (Fin.append
                  (submoduleFrequencyTuple B (orthogonalSubmodule B A) P) S.1)) ^ 2 +
          ((2 ^ q : ℕ) : ℝ) *
            ∑ b : Fin p → F2,
              ∑ T : fixedPrefixIndependentCompletions (q := q) A
                  (orthogonalToggleFrequency A P b),
                (fourierCoeff B F
                  (Fin.append (Fin.append (orthogonalToggleFrequency A P b) T.1)
                    (fun _ : Fin n => 0))) ^ 2) := by
  classical
  let W : Submodule F2 V := orthogonalSubmodule B A
  let restrictedSum : ℝ :=
    ∑ T : fixedPrefixIndependentCompletions (q := q) A P,
      (submoduleFourierCoeff B W (submoduleTupleRestriction F W)
        (Fin.append (Fin.append P T.1) (fun _ : Fin n => 0))) ^ 2
  let restrictedZoomSum : ℝ :=
    ∑ S : prefixIndependentCompletions (q := q) (submoduleFrequencyTuple B W P),
      (fourierCoeff (selfDualPairing W)
        (zoomLevel (p + q) n (submoduleTupleRestriction F W))
        (Fin.append (submoduleFrequencyTuple B W P) S.1)) ^ 2
  let shiftedAvoidingSum : ℝ :=
    ((2 ^ q : ℕ) : ℝ) *
      ∑ b : Fin p → F2,
        ∑ T : fixedPrefixIndependentCompletions (q := q) A
            (orthogonalToggleFrequency A P b),
          (fourierCoeff B F
            (Fin.append (Fin.append (orthogonalToggleFrequency A P b) T.1)
              (fun _ : Fin n => 0))) ^ 2
  have hbase :=
    sum_fixedPrefixIndependentCompletions_single_tail_sq_le_crude_avoiding
      (A := A) hB hF P target hn
  have hG : BasisInvariant (submoduleTupleRestriction F W) := by
    dsimp [W]
    exact submoduleTupleRestriction_basisInvariant hF (orthogonalSubmodule B A)
  have hrestricted : restrictedSum ≤ ((2 ^ q : ℕ) : ℝ) * restrictedZoomSum := by
    dsimp [restrictedSum, restrictedZoomSum, W]
    exact
      sum_fixedPrefixIndependentCompletions_submoduleFourierCoeff_sq_le_toggleFiber_mul_zoomLevel
        hB hA P hG
  have hinner :
      restrictedSum + shiftedAvoidingSum ≤
        ((2 ^ q : ℕ) : ℝ) * restrictedZoomSum + shiftedAvoidingSum :=
    add_le_add hrestricted le_rfl
  calc
    (∑ T : fixedPrefixIndependentCompletions (q := q) A P,
        (fourierCoeff B F (Fin.append (Fin.append P T.1) (Pi.single target A))) ^ 2)
        ≤ zoomOutCrudeFactor (p + q) n * (restrictedSum + shiftedAvoidingSum) := by
          exact hbase
    _ ≤ zoomOutCrudeFactor (p + q) n *
        (((2 ^ q : ℕ) : ℝ) * restrictedZoomSum + shiftedAvoidingSum) := by
          exact mul_le_mul_of_nonneg_left hinner (zoomOutCrudeFactor_nonneg (p + q) n)
    _ = zoomOutCrudeFactor (p + q) n *
        (((2 ^ q : ℕ) : ℝ) *
            ∑ S : prefixIndependentCompletions (q := q)
                (submoduleFrequencyTuple B (orthogonalSubmodule B A) P),
              (fourierCoeff (selfDualPairing (orthogonalSubmodule B A))
                (zoomLevel (p + q) n
                  (submoduleTupleRestriction F (orthogonalSubmodule B A)))
                (Fin.append
                  (submoduleFrequencyTuple B (orthogonalSubmodule B A) P) S.1)) ^ 2 +
          ((2 ^ q : ℕ) : ℝ) *
            ∑ b : Fin p → F2,
              ∑ T : fixedPrefixIndependentCompletions (q := q) A
                  (orthogonalToggleFrequency A P b),
                (fourierCoeff B F
                  (Fin.append (Fin.append (orthogonalToggleFrequency A P b) T.1)
                    (fun _ : Fin n => 0))) ^ 2) := by
          rfl

/--
Summed crude square bound for a fixed nonzero tail coordinate.

This is the finite-sum form used in the induction step of TR18-006 Lemma 3.19:
after fixing the first frequency `A`, the pointwise Lemma 3.4 square bound is
summed over all independent prefix completions.
-/
theorem sum_fourierCoeff_single_tail_sq_le_crude
    {r n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {B : Pairing V} (hB : PairingOrthogonal B)
    {A : V} {F : HVertex (Fin (r + n)) V → ℝ} (hF : BasisInvariant F)
    (target : Fin n) (hn : 0 < n) :
    (∑ T : consIndependentFrequencies (r := r) A,
        (fourierCoeff B F (Fin.append T.1 (Pi.single target A))) ^ 2) ≤
      zoomOutCrudeFactor r n *
        ((∑ T : consIndependentFrequencies (r := r) A,
            (submoduleFourierCoeff B (orthogonalSubmodule B A)
                (submoduleTupleRestriction F (orthogonalSubmodule B A))
                (Fin.append T.1 (fun _ : Fin n => 0))) ^ 2) +
          ∑ T : consIndependentFrequencies (r := r) A,
            ∑ D : prefixAvoidingSubspace A T.1,
              (prefixAvoidingSubspaceFourierCoeff B F A T.1 T.2 D) ^ 2) := by
  classical
  calc
    (∑ T : consIndependentFrequencies (r := r) A,
        (fourierCoeff B F (Fin.append T.1 (Pi.single target A))) ^ 2)
        ≤ ∑ T : consIndependentFrequencies (r := r) A,
            zoomOutCrudeFactor r n *
              ((submoduleFourierCoeff B (orthogonalSubmodule B A)
                  (submoduleTupleRestriction F (orthogonalSubmodule B A))
                  (Fin.append T.1 (fun _ : Fin n => 0))) ^ 2 +
                ∑ D : prefixAvoidingSubspace A T.1,
                  (prefixAvoidingSubspaceFourierCoeff B F A T.1 T.2 D) ^ 2) := by
          exact Finset.sum_le_sum fun T _ => by
            dsimp [zoomOutCrudeFactor]
            exact fourierCoeff_single_tail_sq_le_crude hB T.2 hF target hn
    _ = zoomOutCrudeFactor r n *
          ((∑ T : consIndependentFrequencies (r := r) A,
              (submoduleFourierCoeff B (orthogonalSubmodule B A)
                  (submoduleTupleRestriction F (orthogonalSubmodule B A))
                  (Fin.append T.1 (fun _ : Fin n => 0))) ^ 2) +
            ∑ T : consIndependentFrequencies (r := r) A,
              ∑ D : prefixAvoidingSubspace A T.1,
                (prefixAvoidingSubspaceFourierCoeff B F A T.1 T.2 D) ^ 2) := by
          rw [← Finset.mul_sum]
          congr 1
          rw [Finset.sum_add_distrib]

/--
The summed crude square bound with the second contribution written as an explicit sum over
prefix toggles instead of over avoiding subspaces, matching the change-of-variables step in
the `j ≥ 1` case of the proof of TR18-006 Lemma 3.19.
-/
theorem sum_fourierCoeff_single_tail_sq_le_crude_prefixToggle
    {r n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {B : Pairing V} (hB : PairingOrthogonal B)
    {A : V} {F : HVertex (Fin (r + n)) V → ℝ} (hF : BasisInvariant F)
    (target : Fin n) (hn : 0 < n) :
    (∑ T : consIndependentFrequencies (r := r) A,
        (fourierCoeff B F (Fin.append T.1 (Pi.single target A))) ^ 2) ≤
      zoomOutCrudeFactor r n *
        ((∑ T : consIndependentFrequencies (r := r) A,
            (submoduleFourierCoeff B (orthogonalSubmodule B A)
                (submoduleTupleRestriction F (orthogonalSubmodule B A))
                (Fin.append T.1 (fun _ : Fin n => 0))) ^ 2) +
          ∑ T : consIndependentFrequencies (r := r) A,
            ∑ a : Fin r → F2,
              (fourierCoeff B F
                (Fin.append
                  (orthogonalToggleFrequency A T.1 a) (fun _ : Fin n => 0))) ^ 2) := by
  classical
  have hbase := sum_fourierCoeff_single_tail_sq_le_crude (A := A) hB hF target hn
  have hrewrite :
      (∑ T : consIndependentFrequencies (r := r) A,
          ∑ D : prefixAvoidingSubspace A T.1,
            (prefixAvoidingSubspaceFourierCoeff B F A T.1 T.2 D) ^ 2) =
        ∑ T : consIndependentFrequencies (r := r) A,
          ∑ a : Fin r → F2,
            (fourierCoeff B F
              (Fin.append
                (orthogonalToggleFrequency A T.1 a) (fun _ : Fin n => 0))) ^ 2 := by
    apply Finset.sum_congr rfl
    intro T _
    exact sum_prefixAvoidingSubspaceFourierCoeff_sq_eq_prefixToggle B F T.2
  rw [hrewrite] at hbase
  exact hbase

/--
Summed crude square bound with the avoiding contribution collapsed by the prefix-toggle
permutation. The remaining term is the restricted hyperplane coefficient sum.
-/
theorem sum_fourierCoeff_single_tail_sq_le_crude_collapsed
    {r n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {B : Pairing V} (hB : PairingOrthogonal B)
    {A : V} {F : HVertex (Fin (r + n)) V → ℝ} (hF : BasisInvariant F)
    (target : Fin n) (hn : 0 < n) :
    (∑ T : consIndependentFrequencies (r := r) A,
        (fourierCoeff B F (Fin.append T.1 (Pi.single target A))) ^ 2) ≤
      zoomOutCrudeFactor r n *
        ((∑ T : consIndependentFrequencies (r := r) A,
            (submoduleFourierCoeff B (orthogonalSubmodule B A)
                (submoduleTupleRestriction F (orthogonalSubmodule B A))
                (Fin.append T.1 (fun _ : Fin n => 0))) ^ 2) +
          ((2 ^ r : ℕ) : ℝ) *
            ∑ T : consIndependentFrequencies (r := r) A,
              (fourierCoeff B F (Fin.append T.1 (fun _ : Fin n => 0))) ^ 2) := by
  classical
  have hbase :=
    sum_fourierCoeff_single_tail_sq_le_crude_prefixToggle (A := A) hB hF target hn
  have hcollapse :
      (∑ T : consIndependentFrequencies (r := r) A,
          ∑ a : Fin r → F2,
            (fourierCoeff B F
              (Fin.append
                (orthogonalToggleFrequency A T.1 a) (fun _ : Fin n => 0))) ^ 2) =
        ((2 ^ r : ℕ) : ℝ) *
          ∑ T : consIndependentFrequencies (r := r) A,
            (fourierCoeff B F (Fin.append T.1 (fun _ : Fin n => 0))) ^ 2 := by
    exact sum_consIndependentFrequencies_sum_prefixToggle_eq_card_mul
      (A := A)
      (g := fun T : Fin r → V =>
        (fourierCoeff B F (Fin.append T (fun _ : Fin n => 0))) ^ 2)
  rw [hcollapse] at hbase
  exact hbase

/--
Collapsed square bound with the restricted hyperplane term converted to ordinary submodule
Fourier coefficients. The conversion costs only the `2^r` coordinatewise `A`-toggle fiber.
-/
theorem sum_fourierCoeff_single_tail_sq_le_crude_collapsed_submoduleFrequency
    {r n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {B : Pairing V} (hB : PairingOrthogonal B)
    {A : V} (hA : A ≠ 0) {F : HVertex (Fin (r + n)) V → ℝ} (hF : BasisInvariant F)
    (target : Fin n) (hn : 0 < n) :
    (∑ T : consIndependentFrequencies (r := r) A,
        (fourierCoeff B F (Fin.append T.1 (Pi.single target A))) ^ 2) ≤
      zoomOutCrudeFactor r n *
        (((2 ^ r : ℕ) : ℝ) *
            ∑ S : Fin r → orthogonalSubmodule B A,
              (fourierCoeff (selfDualPairing (orthogonalSubmodule B A))
                (submoduleTupleRestriction F (orthogonalSubmodule B A))
                (Fin.append S (fun _ : Fin n => 0))) ^ 2 +
          ((2 ^ r : ℕ) : ℝ) *
            ∑ T : consIndependentFrequencies (r := r) A,
              (fourierCoeff B F (Fin.append T.1 (fun _ : Fin n => 0))) ^ 2) := by
  classical
  let W : Submodule F2 V := orthogonalSubmodule B A
  let restrictedSum : ℝ :=
    ∑ T : consIndependentFrequencies (r := r) A,
      (submoduleFourierCoeff B W (submoduleTupleRestriction F W)
        (Fin.append T.1 (fun _ : Fin n => 0))) ^ 2
  let submoduleSum : ℝ :=
    ∑ S : Fin r → W,
      (fourierCoeff (selfDualPairing W) (submoduleTupleRestriction F W)
        (Fin.append S (fun _ : Fin n => 0))) ^ 2
  let zeroTailSum : ℝ :=
    ∑ T : consIndependentFrequencies (r := r) A,
      (fourierCoeff B F (Fin.append T.1 (fun _ : Fin n => 0))) ^ 2
  have hbase := sum_fourierCoeff_single_tail_sq_le_crude_collapsed
    (A := A) hB hF target hn
  have hrestricted :
      restrictedSum ≤ ((2 ^ r : ℕ) : ℝ) * submoduleSum := by
    dsimp [restrictedSum, submoduleSum, W]
    exact sum_consIndependent_submoduleFourierCoeff_append_zero_sq_le_toggleFiber_mul_sum
      hB hA (submoduleTupleRestriction F (orthogonalSubmodule B A))
  have hinner :
      restrictedSum + ((2 ^ r : ℕ) : ℝ) * zeroTailSum ≤
        ((2 ^ r : ℕ) : ℝ) * submoduleSum + ((2 ^ r : ℕ) : ℝ) * zeroTailSum := by
    exact add_le_add hrestricted le_rfl
  calc
    (∑ T : consIndependentFrequencies (r := r) A,
        (fourierCoeff B F (Fin.append T.1 (Pi.single target A))) ^ 2)
        ≤ zoomOutCrudeFactor r n *
            (restrictedSum + ((2 ^ r : ℕ) : ℝ) * zeroTailSum) := by
          exact hbase
    _ ≤ zoomOutCrudeFactor r n *
          (((2 ^ r : ℕ) : ℝ) * submoduleSum +
            ((2 ^ r : ℕ) : ℝ) * zeroTailSum) := by
          exact mul_le_mul_of_nonneg_left hinner (zoomOutCrudeFactor_nonneg r n)
    _ = zoomOutCrudeFactor r n *
        (((2 ^ r : ℕ) : ℝ) *
            ∑ S : Fin r → orthogonalSubmodule B A,
              (fourierCoeff (selfDualPairing (orthogonalSubmodule B A))
                (submoduleTupleRestriction F (orthogonalSubmodule B A))
                (Fin.append S (fun _ : Fin n => 0))) ^ 2 +
          ((2 ^ r : ℕ) : ℝ) *
            ∑ T : consIndependentFrequencies (r := r) A,
              (fourierCoeff B F (Fin.append T.1 (fun _ : Fin n => 0))) ^ 2) := by
          rfl

/--
Collapsed square bound with the restricted hyperplane term converted to the lower zoom-level
Fourier mass on the hyperplane. This is the form used in the `j ≥ 1` induction step of
TR18-006 Lemma 3.19.
-/
theorem sum_fourierCoeff_single_tail_sq_le_crude_collapsed_submoduleZoomLevel
    {r n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {B : Pairing V} (hB : PairingOrthogonal B)
    {A : V} (hA : A ≠ 0) {F : HVertex (Fin (r + n)) V → ℝ} (hF : BasisInvariant F)
    (target : Fin n) (hn : 0 < n) :
    (∑ T : consIndependentFrequencies (r := r) A,
        (fourierCoeff B F (Fin.append T.1 (Pi.single target A))) ^ 2) ≤
      zoomOutCrudeFactor r n *
        (((2 ^ r : ℕ) : ℝ) *
            ∑ S : Fin r → orthogonalSubmodule B A,
              (fourierCoeff (selfDualPairing (orthogonalSubmodule B A))
                (zoomLevel r n
                  (submoduleTupleRestriction F (orthogonalSubmodule B A))) S) ^ 2 +
          ((2 ^ r : ℕ) : ℝ) *
            ∑ T : consIndependentFrequencies (r := r) A,
              (fourierCoeff B F (Fin.append T.1 (fun _ : Fin n => 0))) ^ 2) := by
  classical
  let W : Submodule F2 V := orthogonalSubmodule B A
  let restrictedSum : ℝ :=
    ∑ T : consIndependentFrequencies (r := r) A,
      (submoduleFourierCoeff B W (submoduleTupleRestriction F W)
        (Fin.append T.1 (fun _ : Fin n => 0))) ^ 2
  let submoduleZoomLevelSum : ℝ :=
    ∑ S : Fin r → W,
      (fourierCoeff (selfDualPairing W) (zoomLevel r n (submoduleTupleRestriction F W)) S) ^ 2
  let zeroTailSum : ℝ :=
    ∑ T : consIndependentFrequencies (r := r) A,
      (fourierCoeff B F (Fin.append T.1 (fun _ : Fin n => 0))) ^ 2
  have hbase := sum_fourierCoeff_single_tail_sq_le_crude_collapsed
    (A := A) hB hF target hn
  have hG : BasisInvariant (submoduleTupleRestriction F W) := by
    dsimp [W]
    exact submoduleTupleRestriction_basisInvariant hF (orthogonalSubmodule B A)
  have hrestricted :
      restrictedSum ≤ ((2 ^ r : ℕ) : ℝ) * submoduleZoomLevelSum := by
    dsimp [restrictedSum, submoduleZoomLevelSum, W]
    exact sum_consIndependent_submoduleFourierCoeff_append_zero_sq_le_toggleFiber_mul_zoomLevel_sum
      hB hA hG
  have hinner :
      restrictedSum + ((2 ^ r : ℕ) : ℝ) * zeroTailSum ≤
        ((2 ^ r : ℕ) : ℝ) * submoduleZoomLevelSum +
          ((2 ^ r : ℕ) : ℝ) * zeroTailSum := by
    exact add_le_add hrestricted le_rfl
  calc
    (∑ T : consIndependentFrequencies (r := r) A,
        (fourierCoeff B F (Fin.append T.1 (Pi.single target A))) ^ 2)
        ≤ zoomOutCrudeFactor r n *
            (restrictedSum + ((2 ^ r : ℕ) : ℝ) * zeroTailSum) := by
          exact hbase
    _ ≤ zoomOutCrudeFactor r n *
          (((2 ^ r : ℕ) : ℝ) * submoduleZoomLevelSum +
            ((2 ^ r : ℕ) : ℝ) * zeroTailSum) := by
          exact mul_le_mul_of_nonneg_left hinner (zoomOutCrudeFactor_nonneg r n)
    _ = zoomOutCrudeFactor r n *
        (((2 ^ r : ℕ) : ℝ) *
            ∑ S : Fin r → orthogonalSubmodule B A,
              (fourierCoeff (selfDualPairing (orthogonalSubmodule B A))
                (zoomLevel r n
                  (submoduleTupleRestriction F (orthogonalSubmodule B A))) S) ^ 2 +
          ((2 ^ r : ℕ) : ℝ) *
            ∑ T : consIndependentFrequencies (r := r) A,
              (fourierCoeff B F (Fin.append T.1 (fun _ : Fin n => 0))) ^ 2) := by
          rfl

/--
Collapsed square bound with the restricted hyperplane term bounded by the submodule `L²` norm
(Parseval). This is the finite Fourier form of the first induction contribution in TR18-006
Lemma 3.19.
-/
theorem sum_fourierCoeff_single_tail_sq_le_crude_collapsed_submoduleAvg
    {r n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {B : Pairing V} (hB : PairingOrthogonal B)
    {A : V} (hA : A ≠ 0) {F : HVertex (Fin (r + n)) V → ℝ} (hF : BasisInvariant F)
    (target : Fin n) (hn : 0 < n) :
    (∑ T : consIndependentFrequencies (r := r) A,
        (fourierCoeff B F (Fin.append T.1 (Pi.single target A))) ^ 2) ≤
      zoomOutCrudeFactor r n *
        (((2 ^ r : ℕ) : ℝ) *
            Probability.avg (fun x : HVertex (Fin (r + n)) (orthogonalSubmodule B A) =>
              (submoduleTupleRestriction F (orthogonalSubmodule B A) x) ^ 2) +
          ((2 ^ r : ℕ) : ℝ) *
            ∑ T : consIndependentFrequencies (r := r) A,
              (fourierCoeff B F (Fin.append T.1 (fun _ : Fin n => 0))) ^ 2) := by
  classical
  let W : Submodule F2 V := orthogonalSubmodule B A
  let restrictedSum : ℝ :=
    ∑ T : consIndependentFrequencies (r := r) A,
      (submoduleFourierCoeff B W (submoduleTupleRestriction F W)
        (Fin.append T.1 (fun _ : Fin n => 0))) ^ 2
  let restrictedAvg : ℝ :=
    Probability.avg (fun x : HVertex (Fin (r + n)) W => (submoduleTupleRestriction F W x) ^ 2)
  let zeroTailSum : ℝ :=
    ∑ T : consIndependentFrequencies (r := r) A,
      (fourierCoeff B F (Fin.append T.1 (fun _ : Fin n => 0))) ^ 2
  have hbase := sum_fourierCoeff_single_tail_sq_le_crude_collapsed
    (A := A) hB hF target hn
  have hrestricted :
      restrictedSum ≤ ((2 ^ r : ℕ) : ℝ) * restrictedAvg := by
    dsimp [restrictedSum, restrictedAvg, W]
    exact sum_consIndependent_submoduleFourierCoeff_append_zero_sq_le_toggleFiber_mul_avg_sq
      hB hA (submoduleTupleRestriction F (orthogonalSubmodule B A))
  have hinner :
      restrictedSum + ((2 ^ r : ℕ) : ℝ) * zeroTailSum ≤
        ((2 ^ r : ℕ) : ℝ) * restrictedAvg + ((2 ^ r : ℕ) : ℝ) * zeroTailSum := by
    exact add_le_add hrestricted le_rfl
  calc
    (∑ T : consIndependentFrequencies (r := r) A,
        (fourierCoeff B F (Fin.append T.1 (Pi.single target A))) ^ 2)
        ≤ zoomOutCrudeFactor r n *
            (restrictedSum + ((2 ^ r : ℕ) : ℝ) * zeroTailSum) := by
          exact hbase
    _ ≤ zoomOutCrudeFactor r n *
          (((2 ^ r : ℕ) : ℝ) * restrictedAvg +
            ((2 ^ r : ℕ) : ℝ) * zeroTailSum) := by
          exact mul_le_mul_of_nonneg_left hinner (zoomOutCrudeFactor_nonneg r n)
    _ = zoomOutCrudeFactor r n *
        (((2 ^ r : ℕ) : ℝ) *
            Probability.avg (fun x : HVertex (Fin (r + n)) (orthogonalSubmodule B A) =>
              (submoduleTupleRestriction F (orthogonalSubmodule B A) x) ^ 2) +
          ((2 ^ r : ℕ) : ℝ) *
            ∑ T : consIndependentFrequencies (r := r) A,
              (fourierCoeff B F (Fin.append T.1 (fun _ : Fin n => 0))) ^ 2) := by
          rfl

/-- For a `{0,1}`-valued function `F` that is `(r + 1, ε)`-pseudorandom, the restriction to the
orthogonal hyperplane `W_A` of a nonzero `A` has `L²` norm squared at most `ε`. -/
theorem avg_sq_submoduleTupleRestriction_orthogonal_le_eps
    {ell r : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    {B : Pairing V} (hB : PairingOrthogonal B) {A : V} (hA : A ≠ 0)
    {F : HVertex (Fin ell) V → ℝ} {eps : ℝ}
    (hpr : HPseudorandom F (r + 1) eps) (h01 : ∀ x, F x = 0 ∨ F x = 1) :
    Probability.avg (fun x : HVertex (Fin ell) (orthogonalSubmodule B A) =>
        (submoduleTupleRestriction F (orthogonalSubmodule B A) x) ^ 2) ≤ eps := by
  let W : Submodule F2 V := orthogonalSubmodule B A
  have hprW :
      HPseudorandom (submoduleTupleRestriction F W) r eps := by
    dsimp [W]
    exact HPseudorandom.orthogonalRestriction_succ hB hA hpr
  have h01W : ∀ x : HVertex (Fin ell) W, submoduleTupleRestriction F W x = 0 ∨
      submoduleTupleRestriction F W x = 1 := by
    intro x
    exact h01 (fun i => ((x i : W) : V))
  calc
    Probability.avg (fun x : HVertex (Fin ell) W => (submoduleTupleRestriction F W x) ^ 2)
        = Probability.avg (submoduleTupleRestriction F W) := by
          exact avg_sq_eq_avg_of_forall_eq_zero_or_one (submoduleTupleRestriction F W) h01W
    _ ≤ eps := hprW.avg_le_eps

/--
Collapsed square bound for `{0,1}`-valued pseudorandom functions: the restricted hyperplane
contribution is bounded by `2^r ε`.
-/
theorem sum_fourierCoeff_single_tail_sq_le_crude_collapsed_pseudorandom
    {r n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    {B : Pairing V} (hB : PairingOrthogonal B)
    {A : V} (hA : A ≠ 0) {F : HVertex (Fin (r + n)) V → ℝ} (hF : BasisInvariant F)
    {eps : ℝ} (hpr : HPseudorandom F (r + 1) eps) (h01 : ∀ x, F x = 0 ∨ F x = 1)
    (target : Fin n) (hn : 0 < n) :
    (∑ T : consIndependentFrequencies (r := r) A,
        (fourierCoeff B F (Fin.append T.1 (Pi.single target A))) ^ 2) ≤
      zoomOutCrudeFactor r n *
        (((2 ^ r : ℕ) : ℝ) * eps +
          ((2 ^ r : ℕ) : ℝ) *
            ∑ T : consIndependentFrequencies (r := r) A,
              (fourierCoeff B F (Fin.append T.1 (fun _ : Fin n => 0))) ^ 2) := by
  classical
  let restrictedAvg : ℝ :=
    Probability.avg (fun x : HVertex (Fin (r + n)) (orthogonalSubmodule B A) =>
      (submoduleTupleRestriction F (orthogonalSubmodule B A) x) ^ 2)
  let zeroTailSum : ℝ :=
    ∑ T : consIndependentFrequencies (r := r) A,
      (fourierCoeff B F (Fin.append T.1 (fun _ : Fin n => 0))) ^ 2
  have hbase := sum_fourierCoeff_single_tail_sq_le_crude_collapsed_submoduleAvg
    hB hA hF target hn
  have havg : restrictedAvg ≤ eps := by
    dsimp [restrictedAvg]
    exact avg_sq_submoduleTupleRestriction_orthogonal_le_eps hB hA hpr h01
  have hinner :
      ((2 ^ r : ℕ) : ℝ) * restrictedAvg + ((2 ^ r : ℕ) : ℝ) * zeroTailSum ≤
        ((2 ^ r : ℕ) : ℝ) * eps + ((2 ^ r : ℕ) : ℝ) * zeroTailSum := by
    have hpow_nonneg : 0 ≤ ((2 ^ r : ℕ) : ℝ) := by
      exact_mod_cast Nat.zero_le (2 ^ r)
    exact add_le_add_left (mul_le_mul_of_nonneg_left havg hpow_nonneg) _
  calc
    (∑ T : consIndependentFrequencies (r := r) A,
        (fourierCoeff B F (Fin.append T.1 (Pi.single target A))) ^ 2)
        ≤ zoomOutCrudeFactor r n *
            (((2 ^ r : ℕ) : ℝ) * restrictedAvg +
              ((2 ^ r : ℕ) : ℝ) * zeroTailSum) := by
          exact hbase
    _ ≤ zoomOutCrudeFactor r n *
          (((2 ^ r : ℕ) : ℝ) * eps + ((2 ^ r : ℕ) : ℝ) * zeroTailSum) := by
          exact mul_le_mul_of_nonneg_left hinner (zoomOutCrudeFactor_nonneg r n)

end Grassmann.Pseudorandom
