import Probability.Average.Basic
import Probability.Average.Lemmas
import Grassmann.BilinearForms.Fiber.Cylinder.AnchorStripQuotient
import Grassmann.BilinearForms.Fiber.Strip.AffineStripDensity

/-! Quantitative bounds on the energy captured by proper-cut anchors
for cylinder union indicators. -/

noncomputable section

namespace Grassmann.BilinearForms.Anchors

open Grassmann.BilinearForms Boolean
open Grassmann.BilinearForms.Cylinders Boolean Grassmann.BilinearForms.AffineStrips
open Classical
open scoped BigOperators

/-- Equation (6.2) bounds the number of genuine quotient-image offsets
which occur in the subsequent union bound. -/
theorem ProperCutAnchor.card_quotient_image_le {n r : ℕ}
    (D : ProperCutAnchor n) (hD : D.complexity ≤ r) :
    (Fintype.card (D.frequencySpace.map D.quotientMap) : ℝ) ≤ (2 : ℝ) ^ (r * n) := by
  let I := D.frequencySpace.map D.quotientMap
  have hdim : Module.finrank F2 I ≤ r * n :=
    D.finrank_quotient_image_le.trans (Nat.mul_le_mul_right n hD)
  have hc : Fintype.card I = 2 ^ Module.finrank F2 I := by
    rw [Module.card_eq_pow_finrank (K := F2)]
    norm_num
  change (Fintype.card I : ℝ) ≤ _
  rw [hc]
  exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < 2) hdim

/-- A surviving quotient strip has the dimensions and nonzero factors
needed for the uniform affine rank-one incidence estimate. -/
theorem quotientStrip_rankOne_density_le {n r : ℕ}
    (D : ProperCutAnchor n) (hD : D.complexity ≤ r) (hn : r + 3 ≤ n)
    (i : Fin n) (hP : Pi.single i 1 ∉ D.singletonP)
    (hQ : Pi.single i 1 ∉ D.singletonQ)
    (C : TensorSpace (Module.finrank F2 (BinaryVector n ⧸ D.singletonP))
      (Module.finrank F2 (BinaryVector n ⧸ D.singletonQ))
      (Module.finrank F2 (BinaryVector n ⧸ D.singletonR))) :
    Probability.avg (fun A : tensorStrip
      (quotientCoordinates D.singletonP (Pi.single i 1))
      (quotientCoordinates D.singletonQ (Pi.single i 1)) =>
      if IsPartitionRankAtMostOne (C + A.1) then (1 : ℝ) else 0) ≤
      5 / (2 : ℝ) ^ ((n - r) * (n - r - 1)) := by
  have hdimP : Module.finrank F2 D.singletonP ≤ r := by
    unfold ProperCutAnchor.complexity at hD
    omega
  have hdimQ : Module.finrank F2 D.singletonQ ≤ r := by
    unfold ProperCutAnchor.complexity at hD
    omega
  have hdimR : Module.finrank F2 D.singletonR ≤ r := by
    unfold ProperCutAnchor.complexity at hD
    omega
  have ha : quotientCoordinates D.singletonP (Pi.single i 1) ≠ 0 := by
    intro hz
    exact hP ((quotientCoordinates_eq_zero_iff _ _).1 hz)
  have hb : quotientCoordinates D.singletonQ (Pi.single i 1) ≠ 0 := by
    intro hz
    exact hQ ((quotientCoordinates_eq_zero_iff _ _).1 hz)
  have h := affineStrip_rankOne_density_le _ ha _ hb C (by omega)
    (quotient_finrank_ge _ hdimP) (quotient_finrank_ge _ hdimQ)
    (quotient_finrank_ge _ hdimR)
  let S := tensorStrip (r := Module.finrank F2 (BinaryVector n ⧸ D.singletonR))
    (quotientCoordinates D.singletonP (Pi.single i 1))
    (quotientCoordinates D.singletonQ (Pi.single i 1))
  have hinst : (Subtype.fintype (fun A => A ∈ S)) = tensorFrequencySubmoduleFintype S :=
    Subsingleton.elim _ _
  rw [hinst] at h
  exact h

/-- Each nonexceptional strip has exponentially small incidence with the
actual anchored rank-one neighborhood. -/
theorem crossStrip_rankOneNeighborhood_avg_le {n r : ℕ}
    (D : ProperCutAnchor n) (hD : D.complexity ≤ r) (hn : r + 3 ≤ n)
    (i : Fin n) (hP : Pi.single i 1 ∉ D.singletonP)
    (hQ : Pi.single i 1 ∉ D.singletonQ) (A0 : TensorSpace n n n) :
    Probability.avg (fun A : crossStrip i =>
      if A.1 ∈ D.rankOneNeighborhood A0 then (1 : ℝ) else 0) ≤
      5 * (2 : ℝ) ^ (r * n) / (2 : ℝ) ^ ((n - r) * (n - r - 1)) := by
  let I := D.frequencySpace.map D.quotientMap
  have hcard : (Fintype.card I : ℝ) ≤ (2 : ℝ) ^ (r * n) := D.card_quotient_image_le hD
  calc
    _ ≤ ∑ v : I,
        Probability.avg (fun A : tensorStrip
          (quotientCoordinates D.singletonP (Pi.single i 1))
          (quotientCoordinates D.singletonQ (Pi.single i 1)) =>
          if IsPartitionRankAtMostOne (-(D.quotientMap A0 + v.1) + A.1)
            then (1 : ℝ) else 0) :=
      crossStrip_rankOneNeighborhood_avg_le_sum_quotient D i A0
    _ ≤ ∑ v : I, 5 / (2 : ℝ) ^ ((n - r) * (n - r - 1)) := by
      apply Finset.sum_le_sum
      intro v _
      exact quotientStrip_rankOne_density_le D hD hn i hP hQ _
    _ = (Fintype.card I : ℝ) * (5 / (2 : ℝ) ^ ((n - r) * (n - r - 1))) := by
      simp
    _ ≤ (2 : ℝ) ^ (r * n) * (5 / (2 : ℝ) ^ ((n - r) * (n - r - 1))) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by ring

/-- Theorem 6.1: every anchor of bounded stated complexity captures only
the displayed vanishing proportion of the actual cylinder-union energy. -/
theorem crossCylinderUnion_anchor_energy_le {n r : ℕ}
    (D : ProperCutAnchor n) (hD : D.complexity ≤ r) (hn : r + 3 ≤ n)
    (t : BinaryVector n) (ht : t ≠ 0) (A0 : TensorSpace n n n) :
    (∑ A ∈ D.rankOneNeighborhood A0,
        tensorFourierCoeff (crossCylinderUnionIndicator t) A ^ 2) /
      ((n : ℝ) * (1 / (2 : ℝ) ^ (n * (2 * n - 1)))) ≤
    (r : ℝ) / n + 5 * (2 : ℝ) ^ (r * n) /
        (2 : ℝ) ^ ((n - r) * (n - r - 1)) +
      ((n - 1 : ℕ) : ℝ) * (1 / (2 : ℝ) ^ (n * (2 * n - 1))) *
        (2 : ℝ) ^ (2 * n) := by
  let B := D.rankOneNeighborhood A0
  let K : ℝ := 5 * (2 : ℝ) ^ (r * n) / (2 : ℝ) ^ ((n - r) * (n - r - 1))
  let q (i : Fin n) : ℝ := Probability.avg (fun A : crossStrip i =>
    if A.1 ∈ B then (1 : ℝ) else 0)
  have hK : 0 ≤ K := by positivity
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hratio (i : Fin n) :
      ((B.filter (fun A => A ∈ crossStrip i)).card : ℝ) /
        (Fintype.card {A : TensorSpace n n n // A ∈ crossStrip i} : ℝ) = q i := by
    dsimp [q]
    rw [Probability.avg_dite_indicator]
    have hcard : (Finset.univ.filter (fun A : crossStrip i => A.1 ∈ B)).card =
        (B.filter (fun A => A ∈ crossStrip i)).card := by
      apply Finset.card_bij (fun A _ => A.1)
      · intro A hA
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hA).2, A.2⟩
      · intro A _ A' _ hAA'
        exact Subtype.ext hAA'
      · intro A hA
        refine ⟨⟨A, (Finset.mem_filter.mp hA).2⟩, ?_, rfl⟩
        simp [(Finset.mem_filter.mp hA).1]
    rw [hcard]
  have hpoint (i : Fin n) : q i ≤
      (if Pi.single i 1 ∈ D.singletonP ∨ Pi.single i 1 ∈ D.singletonQ
        then (1 : ℝ) else 0) + K := by
    by_cases hi : Pi.single i 1 ∈ D.singletonP ∨ Pi.single i 1 ∈ D.singletonQ
    · have hq : q i ≤ 1 := by
        calc
          _ ≤ Probability.avg (fun _ : crossStrip i => (1 : ℝ)) :=
            Probability.avg_le_avg (fun A => by split_ifs <;> norm_num)
          _ = 1 := Probability.avg_const 1
      rw [ite_eq_left hi]
      linarith
    · have hq := crossStrip_rankOneNeighborhood_avg_le D hD hn i
        (fun h => hi (Or.inl h)) (fun h => hi (Or.inr h)) A0
      rw [ite_eq_right hi, zero_add]
      exact hq
  have hsum : (∑ i : Fin n, q i) ≤ (r : ℝ) + (n : ℝ) * K := by
    calc
      _ ≤ ∑ i : Fin n,
          ((if Pi.single i 1 ∈ D.singletonP ∨ Pi.single i 1 ∈ D.singletonQ
            then (1 : ℝ) else 0) + K) := Finset.sum_le_sum (fun i _ => hpoint i)
      _ = ((Finset.univ.filter (fun i : Fin n =>
          Pi.single i 1 ∈ D.singletonP ∨ Pi.single i 1 ∈ D.singletonQ)).card : ℝ) +
            (n : ℝ) * K := by
        rw [Finset.sum_add_distrib]
        simp
      _ ≤ _ := by
        apply add_le_add _ le_rfl
        exact_mod_cast D.card_exceptional_le.trans hD
  have hmean : (1 / (n : ℝ)) * (∑ i : Fin n, q i) ≤ (r : ℝ) / n + K := by
    calc
      _ = (∑ i : Fin n, q i) / n := by ring
      _ ≤ ((r : ℝ) + (n : ℝ) * K) / n :=
        div_le_div_of_nonneg_right hsum (le_of_lt hnR)
      _ = _ := by field_simp [ne_of_gt hnR]
  have henergy := crossCylinderUnion_energy_comparison t ht B
  simp_rw [hratio] at henergy
  have hupper := (abs_le.mp henergy).2
  change _ ≤ (r : ℝ) / n + K + _
  change (∑ A ∈ B, tensorFourierCoeff (crossCylinderUnionIndicator t) A ^ 2) /
      ((n : ℝ) * (1 / (2 : ℝ) ^ (n * (2 * n - 1)))) ≤ _
  linarith

end Grassmann.BilinearForms.Anchors
