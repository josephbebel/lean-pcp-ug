import Probability.Average.Basic
import Probability.Average.Lemmas
import Grassmann.BilinearForms.Fiber.Cylinders
import Grassmann.BilinearForms.Fiber.Cylinder.CylinderGeometry
import Grassmann.BilinearForms.PartitionRank.Energy
import Grassmann.BilinearForms.PartitionRank.PacketKernel

/-! The exact signed Fourier formula for a single cylinder indicator. -/

noncomputable section

namespace Grassmann.BilinearForms.Cylinders

open Grassmann.BilinearForms Boolean
open Classical
open scoped BigOperators

/-- The literal real indicator of the physical cross cylinder. -/
def crossCylinderIndicator {n : ℕ} (i : Fin n) (t : BinaryVector n)
    (x : TensorSpace n n n) : ℝ :=
  if crossCylinder i t x then 1 else 0

/-- Restricting an ambient average to one cylinder introduces exactly its
proved density, without changing the signed test function. -/
theorem avg_crossCylinderIndicator_mul {n : ℕ} (i : Fin n) (t : BinaryVector n)
    (g : TensorSpace n n n → ℝ) :
    Probability.avg (fun x => crossCylinderIndicator i t x * g x) =
      (1 / (2 : ℝ) ^ (n * (2 * n - 1))) *
        Probability.avg (fun x : {x : TensorSpace n n n // crossCylinder i t x} => g x.1) := by
  classical
  let C := {x : TensorSpace n n n // crossCylinder i t x}
  have hnonempty : Nonempty C := ⟨crossCylinderEquiv i t (fun _ => 0)⟩
  have hc : (Fintype.card C : ℝ) ≠ 0 := by positivity
  have htotal : (Fintype.card (TensorSpace n n n) : ℝ) ≠ 0 := by positivity
  have hratio : (Fintype.card C : ℝ) / Fintype.card (TensorSpace n n n) =
      1 / (2 : ℝ) ^ (n * (2 * n - 1)) := by
    apply (div_eq_div_iff htotal (by positivity)).2
    rw [one_mul]
    have hcount := crossCylinder_card_mul_codomain_pow i t
    rw [card_binaryVector, ← pow_mul,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcount
    exact_mod_cast hcount
  have hsum : (∑ x : TensorSpace n n n, crossCylinderIndicator i t x * g x) =
      ∑ x : C, g x.1 := by
    simp only [crossCylinderIndicator, ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype _ (fun _ => by simp) g
  unfold Probability.avg
  rw [hsum, ← hratio]
  dsimp [C] at hc ⊢
  field_simp [hc]

/-- Equation (2.6): a cylinder has its exact density times its signed origin
phase on the row-column annihilator strip, and coefficient zero elsewhere. -/
theorem tensorFourierCoeff_crossCylinderIndicator {n : ℕ}
    (i : Fin n) (t : BinaryVector n) (A : TensorSpace n n n) :
    tensorFourierCoeff (crossCylinderIndicator i t) A =
      (1 / (2 : ℝ) ^ (n * (2 * n - 1))) *
        tensorCharacter A (cylinderOrigin i t) * (if A ∈ crossStrip i then 1 else 0) := by
  classical
  have horth : Probability.avg (fun u : cylinderDirection i => tensorCharacter A u.1) =
      if A ∈ crossStrip i then 1 else 0 := by
    have hsym (u : cylinderDirection i) : tensorCharacter A u.1 = tensorCharacter u.1 A := by
      unfold tensorCharacter matrixCharacter
      rw [frobeniusPairing_comm]
    simp_rw [hsym]
    rw [avg_tensorCharacter_submodule, tensorPacketKernelIndicator,
      tensorPacketCommonKernel_cylinderDirection_iff]
  rw [tensorFourierCoeff_eq_avg_mul_character, avg_crossCylinderIndicator_mul]
  rw [← Probability.avg_equiv (cylinderDirectionEquivCrossCylinder i t)]
  change (1 / (2 : ℝ) ^ (n * (2 * n - 1))) *
      Probability.avg (fun u : cylinderDirection i => tensorCharacter A (cylinderOrigin i t + u.1)) = _
  simp_rw [tensorCharacter_add]
  rw [Probability.avg_mul_left, horth]
  ring

end Grassmann.BilinearForms.Cylinders
