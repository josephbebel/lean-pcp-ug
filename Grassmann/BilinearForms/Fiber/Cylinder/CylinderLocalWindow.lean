import Probability.Average.Basic
import Probability.Average.Lemmas
import Grassmann.BilinearForms.Fiber.Cylinder.CylinderEnergyComparison

/-!
# A positive local window for the disjoint-cylinder obstruction

The genuine degree-zero Fourier projection onto one cross strip is the
conditional expectation on the corresponding physical cylinder fibers. Its
global fourth-moment-to-energy ratio is bounded below by `1/2`, even though
bounded anchors capture a vanishing fraction of the union's total energy.
-/

noncomputable section

namespace Grassmann.BilinearForms.Cylinders

open Grassmann.BilinearForms Boolean
open Classical
open scoped BigOperators

/-- The literal finite frequency set underlying the degree-zero window `D_i`. -/
def crossStripFinset {n : ℕ} (i : Fin n) : Finset (TensorSpace n n n) :=
  Finset.univ.filter (fun A => A ∈ crossStrip i)

/-- The actual tensor Fourier projection onto the complete cross strip. -/
def crossStripProjection {n : ℕ} (i : Fin n)
    (f : TensorSpace n n n → ℝ) (T : TensorSpace n n n) : ℝ :=
  ∑ A : TensorSpace n n n, if A ∈ crossStrip i then
    tensorFourierCoeff f A * tensorCharacter A T else 0

/-- The global Fourier energy on the same literal cross-strip window. -/
def crossStripEnergy {n : ℕ} (i : Fin n)
    (f : TensorSpace n n n → ℝ) : ℝ :=
  ∑ A ∈ crossStripFinset i, tensorFourierCoeff f A ^ 2

/-- Equation (8.1): the genuine `D_i` Fourier projection is conditional
expectation on the coset of `cylinderDirection i` through `T`. -/
theorem crossStripProjection_eq_direction_avg {n : ℕ} (i : Fin n)
    (f : TensorSpace n n n → ℝ) (T : TensorSpace n n n) :
    crossStripProjection i f T =
      Probability.avg (fun u : cylinderDirection i => f (T + u.1)) := by
  have horth (A : TensorSpace n n n) :
      Probability.avg (fun u : cylinderDirection i => tensorCharacter A u.1) =
        if A ∈ crossStrip i then 1 else 0 := by
    have hsym (u : cylinderDirection i) :
        tensorCharacter A u.1 = tensorCharacter u.1 A := by
      unfold tensorCharacter matrixCharacter
      rw [frobeniusPairing_comm]
    simp_rw [hsym]
    rw [avg_tensorCharacter_submodule, tensorPacketKernelIndicator,
      tensorPacketCommonKernel_cylinderDirection_iff]
  rw [show Probability.avg (fun u : cylinderDirection i => f (T + u.1)) =
      Probability.avg (fun u : cylinderDirection i => ∑ A : TensorSpace n n n,
        tensorFourierCoeff f A * tensorCharacter A (T + u.1)) by
    apply congrArg Probability.avg
    funext u
    rw [← tensorFourier_inversion]]
  rw [Probability.avg_sum_comm]
  unfold crossStripProjection
  apply Finset.sum_congr rfl
  intro A _
  simp_rw [tensorCharacter_add]
  rw [show (fun u : cylinderDirection i =>
      tensorFourierCoeff f A * (tensorCharacter A T * tensorCharacter A u.1)) =
      fun u => (tensorFourierCoeff f A * tensorCharacter A T) *
        tensorCharacter A u.1 by
    funext u
    ring]
  rw [Probability.avg_mul_left, horth]
  by_cases hA : A ∈ crossStrip i <;> simp [hA]

/-- On its defining physical cylinder, the actual strip projection of the
union indicator is exactly one. -/
theorem crossStripProjection_eq_one_of_mem_crossCylinder {n : ℕ}
    (i : Fin n) (t : BinaryVector n) (T : TensorSpace n n n)
    (hT : crossCylinder i t T) :
    crossStripProjection i (crossCylinderUnionIndicator t) T = 1 := by
  rw [crossStripProjection_eq_direction_avg]
  calc
    _ = Probability.avg (fun _ : cylinderDirection i => (1 : ℝ)) := by
      apply Probability.avg_eq_of_const
      intro u
      have hu := u.property
      change crossCylinder i 0 u.1 at hu
      have hcyl : crossCylinder i t (T + u.1) := by
        constructor
        · intro c
          simp [hT.1 c, hu.1 c]
        · intro r hr
          simp [hT.2 r hr, hu.2 r hr]
      have hunion : crossCylinderUnion t (T + u.1) := ⟨i, hcyl⟩
      simp [crossCylinderUnionIndicator, hunion]
    _ = 1 := Probability.avg_const 1

/-- The pointwise cylinder value supplies `delta_n` to the global fourth
moment of the actual strip projection. -/
theorem crossStripProjection_fourth_moment_ge_density {n : ℕ}
    (i : Fin n) (t : BinaryVector n) :
    1 / (2 : ℝ) ^ (n * (2 * n - 1)) ≤
      Probability.avg (fun T =>
        crossStripProjection i (crossCylinderUnionIndicator t) T ^ 4) := by
  have hcavg : Probability.avg (crossCylinderIndicator i t) =
      1 / (2 : ℝ) ^ (n * (2 * n - 1)) := by
    let hnonempty : Nonempty {x : TensorSpace n n n // crossCylinder i t x} :=
      ⟨⟨fillCrossCylinder i t (fun _ => 0), fillCrossCylinder_mem i t _⟩⟩
    have h := avg_crossCylinderIndicator_mul i t (fun _ => (1 : ℝ))
    rw [@Probability.avg_const _ _ hnonempty] at h
    simpa using h
  rw [← hcavg]
  apply Probability.avg_le_avg
  intro T
  by_cases hT : crossCylinder i t T
  · simp [crossCylinderIndicator, hT,
      crossStripProjection_eq_one_of_mem_crossCylinder i t T hT]
  · simp [crossCylinderIndicator, hT]
    positivity

/-- The exact cardinality of the finite frequency set `D_i`. -/
theorem card_crossStripFinset {n : ℕ} (i : Fin n) :
    (crossStripFinset i).card = 2 ^ (n * (2 * n - 1)) := by
  rw [← Fintype.card_of_subtype _ (show ∀ A : TensorSpace n n n,
    A ∈ crossStripFinset i ↔ A ∈ crossStrip i by
      intro A
      simp [crossStripFinset])]
  exact card_crossStrip i

/-- Filtering `D_i` by a distinct strip gives the exact pair intersection. -/
theorem card_crossStripFinset_filter {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    ((crossStripFinset i).filter (fun A => A ∈ crossStrip j)).card =
      2 ^ (2 * n) := by
  rw [← Fintype.card_of_subtype _ (show ∀ A : TensorSpace n n n,
    A ∈ (crossStripFinset i).filter (fun A => A ∈ crossStrip j) ↔
      A ∈ crossStrip i ⊓ crossStrip j by
        intro A
        simp [crossStripFinset])]
  exact card_crossStrip_inf hij

/-- The diagonal incidence sum for `B = D_i`: one full strip and `n-1`
pair intersections. -/
theorem sum_card_crossStripFinset_filter {n : ℕ} (i : Fin n) :
    (∑ j : Fin n, (((crossStripFinset i).filter
      (fun A => A ∈ crossStrip j)).card : ℝ)) =
      (2 : ℝ) ^ (n * (2 * n - 1)) +
        ((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * n) := by
  rw [show (∑ j : Fin n, (((crossStripFinset i).filter
      (fun A => A ∈ crossStrip j)).card : ℝ)) =
      (((crossStripFinset i).filter
        (fun A => A ∈ crossStrip i)).card : ℝ) +
        ∑ j ∈ Finset.univ.erase i,
          (((crossStripFinset i).filter
            (fun A => A ∈ crossStrip j)).card : ℝ) by
    rw [add_comm]
    exact (Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i)).symm]
  rw [show ((crossStripFinset i).filter
      (fun A => A ∈ crossStrip i)).card = 2 ^ (n * (2 * n - 1)) by
    rw [show (crossStripFinset i).filter
        (fun A => A ∈ crossStrip i) = crossStripFinset i by
      ext A
      simp [crossStripFinset]]
    exact card_crossStripFinset i]
  have hrest : (∑ j ∈ Finset.univ.erase i,
      (((crossStripFinset i).filter
        (fun A => A ∈ crossStrip j)).card : ℝ)) =
      ((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * n) := by
    calc
      _ = ∑ j ∈ Finset.univ.erase i, (2 : ℝ) ^ (2 * n) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hji : i ≠ j := Ne.symm (Finset.mem_erase.mp hj).1
        norm_cast
        exact card_crossStripFinset_filter hji
      _ = _ := by simp
  rw [hrest]
  norm_num [Nat.cast_pow]

/-- Specializing the signed diagonal/off-diagonal estimate to `D_i` gives
the required sharp leading term `delta_n`. -/
theorem crossStripEnergy_union_le {n : ℕ} (i : Fin n)
    (t : BinaryVector n) (ht : t ≠ 0) :
    crossStripEnergy i (crossCylinderUnionIndicator t) ≤
      (1 / (2 : ℝ) ^ (n * (2 * n - 1))) +
        (((n + 1) * (n - 1) : ℕ) : ℝ) *
          (1 / (2 : ℝ) ^ (n * (2 * n - 1))) ^ 2 *
          (2 : ℝ) ^ (2 * n) := by
  let delta : ℝ := 1 / (2 : ℝ) ^ (n * (2 * n - 1))
  have h := crossCylinderUnion_energy_diagonal_error t ht (crossStripFinset i)
  change |crossStripEnergy i (crossCylinderUnionIndicator t) -
    delta ^ 2 * ∑ j : Fin n, (((crossStripFinset i).filter
      (fun A => A ∈ crossStrip j)).card : ℝ)| ≤
      ((n * (n - 1) : ℕ) : ℝ) * delta ^ 2 * (2 : ℝ) ^ (2 * n) at h
  rw [sum_card_crossStripFinset_filter] at h
  have hupp : crossStripEnergy i (crossCylinderUnionIndicator t) ≤
      delta ^ 2 * ((2 : ℝ) ^ (n * (2 * n - 1)) +
        ((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * n)) +
      ((n * (n - 1) : ℕ) : ℝ) * delta ^ 2 * (2 : ℝ) ^ (2 * n) := by
    have hle := (le_abs_self (crossStripEnergy i
      (crossCylinderUnionIndicator t) -
      delta ^ 2 * ((2 : ℝ) ^ (n * (2 * n - 1)) +
        ((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * n)))).trans h
    linarith
  change crossStripEnergy i (crossCylinderUnionIndicator t) ≤
    delta + (((n + 1) * (n - 1) : ℕ) : ℝ) *
      delta ^ 2 * (2 : ℝ) ^ (2 * n)
  calc
    _ ≤ _ := hupp
    _ = _ := by
      dsimp [delta]
      field_simp
      push_cast
      ring

/-- The elementary estimate `n^2 <= 2^n` from dimension four onward. -/
theorem nat_sq_le_two_pow (n : ℕ) (hn : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
      calc
        (n + 1) ^ 2 ≤ 2 * n ^ 2 := by nlinarith
        _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (n + 1) := by rw [pow_succ]; omega

/-- The coefficient `(n+1)(n-1)` in the strip-energy error is at most `2^n`. -/
theorem anchorWindow_coefficient_le_two_pow (n : ℕ) (hn : 2 ≤ n) :
    (n + 1) * (n - 1) ≤ 2 ^ n := by
  have hsub : n - 1 + 1 = n := by omega
  have hspos : 1 ≤ n ^ 2 := by nlinarith
  have hsqsub : n ^ 2 - 1 + 1 = n ^ 2 := Nat.sub_add_cancel hspos
  have hcoeff : (n + 1) * (n - 1) = n ^ 2 - 1 := by nlinarith
  rw [hcoeff]
  by_cases h4 : 4 ≤ n
  · exact (Nat.sub_le _ _).trans (nat_sq_le_two_pow n h4)
  · interval_cases n <;> norm_num

/-- For `n >= 2`, all correction terms in the strip-energy upper bound are
at most its leading density. -/
theorem anchorWindow_relative_error_le_one (n : ℕ) (hn : 2 ≤ n) :
    (((n + 1) * (n - 1) : ℕ) : ℝ) *
      (1 / (2 : ℝ) ^ (n * (2 * n - 1))) * (2 : ℝ) ^ (2 * n) ≤ 1 := by
  have hcoeffNat := anchorWindow_coefficient_le_two_pow n hn
  have hcoeff : (((n + 1) * (n - 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast hcoeffNat
  have hexp : n + 2 * n ≤ n * (2 * n - 1) := by
    have htwo : 2 * n - 1 + 1 = 2 * n := by omega
    nlinarith
  have hpow : (2 : ℝ) ^ (n + 2 * n) ≤
      (2 : ℝ) ^ (n * (2 * n - 1)) :=
    pow_le_pow_right₀ (by norm_num) hexp
  rw [show (((n + 1) * (n - 1) : ℕ) : ℝ) *
      (1 / (2 : ℝ) ^ (n * (2 * n - 1))) * (2 : ℝ) ^ (2 * n) =
    (((n + 1) * (n - 1) : ℕ) : ℝ) * (2 : ℝ) ^ (2 * n) /
      (2 : ℝ) ^ (n * (2 * n - 1)) by ring]
  apply (div_le_one (by positivity)).2
  calc
    (((n + 1) * (n - 1) : ℕ) : ℝ) * (2 : ℝ) ^ (2 * n) ≤
        (2 : ℝ) ^ n * (2 : ℝ) ^ (2 * n) :=
      mul_le_mul_of_nonneg_right hcoeff (by positivity)
    _ = (2 : ℝ) ^ (n + 2 * n) := by rw [pow_add]
    _ ≤ _ := hpow

/-- The global energy of one strip window is at most twice its cylinder
density. -/
theorem crossStripEnergy_union_le_two_density {n : ℕ} (i : Fin n)
    (t : BinaryVector n) (ht : t ≠ 0) (hn : 2 ≤ n) :
    crossStripEnergy i (crossCylinderUnionIndicator t) ≤
      2 * (1 / (2 : ℝ) ^ (n * (2 * n - 1))) := by
  let delta : ℝ := 1 / (2 : ℝ) ^ (n * (2 * n - 1))
  have henergy := crossStripEnergy_union_le i t ht
  have hrelative := anchorWindow_relative_error_le_one n hn
  have hcorrection : (((n + 1) * (n - 1) : ℕ) : ℝ) *
      delta ^ 2 * (2 : ℝ) ^ (2 * n) ≤ delta := by
    have hmul := mul_le_mul_of_nonneg_left hrelative
      (show 0 ≤ delta by positivity)
    calc
      (((n + 1) * (n - 1) : ℕ) : ℝ) * delta ^ 2 * (2 : ℝ) ^ (2 * n) =
          delta * ((((n + 1) * (n - 1) : ℕ) : ℝ) *
            delta * (2 : ℝ) ^ (2 * n)) := by ring
      _ ≤ delta * 1 := hmul
      _ = delta := by ring
  change crossStripEnergy i (crossCylinderUnionIndicator t) ≤ 2 * delta
  change crossStripEnergy i (crossCylinderUnionIndicator t) ≤
    delta + (((n + 1) * (n - 1) : ℕ) : ℝ) *
      delta ^ 2 * (2 : ℝ) ^ (2 * n) at henergy
  linarith

/-- The strip energy is positive because the strip contains the zero
frequency and the union has positive mean. -/
theorem crossStripEnergy_union_pos {n : ℕ} (i : Fin n)
    (t : BinaryVector n) (ht : t ≠ 0) :
    0 < crossStripEnergy i (crossCylinderUnionIndicator t) := by
  have hn : 0 < n := by
    by_contra hn
    have hn0 : n = 0 := by omega
    subst n
    exact ht (Subsingleton.elim _ _)
  have hzero : (0 : TensorSpace n n n) ∈ crossStripFinset i := by
    simp [crossStripFinset]
  have hterm : tensorFourierCoeff (crossCylinderUnionIndicator t) 0 ^ 2 ≤
      crossStripEnergy i (crossCylinderUnionIndicator t) := by
    apply Finset.single_le_sum (fun A _ => sq_nonneg
      (tensorFourierCoeff (crossCylinderUnionIndicator t) A)) hzero
  have hcoeff : 0 < tensorFourierCoeff (crossCylinderUnionIndicator t) 0 := by
    rw [tensorFourierCoeff_zero, avg_crossCylinderUnionIndicator t ht]
    positivity
  exact (sq_pos_of_pos hcoeff).trans_le hterm

/-- Section 9.1 sanity check: the actual degree-zero strip projection has a
dimension-independent global fourth-moment-to-energy ratio. -/
theorem half_le_crossStripProjection_fourth_moment_div_energy {n : ℕ}
    (i : Fin n) (t : BinaryVector n) (ht : t ≠ 0) (hn : 2 ≤ n) :
    (1 / 2 : ℝ) ≤
      Probability.avg (fun T =>
        crossStripProjection i (crossCylinderUnionIndicator t) T ^ 4) /
        crossStripEnergy i (crossCylinderUnionIndicator t) := by
  have hfourth := crossStripProjection_fourth_moment_ge_density i t
  have henergy := crossStripEnergy_union_le_two_density i t ht hn
  have hpos := crossStripEnergy_union_pos i t ht
  apply (le_div_iff₀ hpos).2
  calc
    (1 / 2 : ℝ) * crossStripEnergy i (crossCylinderUnionIndicator t) ≤
        (1 / 2 : ℝ) *
          (2 * (1 / (2 : ℝ) ^ (n * (2 * n - 1)))) :=
      mul_le_mul_of_nonneg_left henergy (by norm_num)
    _ = 1 / (2 : ℝ) ^ (n * (2 * n - 1)) := by ring
    _ ≤ _ := hfourth

end Grassmann.BilinearForms.Cylinders
