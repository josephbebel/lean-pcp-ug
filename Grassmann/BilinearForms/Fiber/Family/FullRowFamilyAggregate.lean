import Probability.Average.Basic
import Probability.Average.Lemmas
import Grassmann.BilinearForms.Fiber.Family.FullRowFamilyCoefficient
import Grassmann.BilinearForms.Fiber.Family.FullRowAnchorOrthogonality

/-! A guarded common-P aggregate bound by the full-row square function. -/

noncomputable section
namespace Grassmann.BilinearForms
open Grassmann.BilinearForms Boolean AffineStrips Classical
open scoped BigOperators

/-- Above Q-rank two the complete common-P anchors have disjoint output
supports, so all nonzero shifts together spend the input energy once. -/
theorem tensorCommonPFamilySpace_guarded_bessel {p q r : ℕ}
    (b b' : NonzeroVector q) (u : TensorSpace p q r → ℝ)
    (Omega : Finset (TensorSpace p q r))
    (hOmega : ∀ X ∈ Omega, 2 < (tensorFlattenV p q r X).rank) :
    (∑ xi : NonzeroVector p, ∑ X ∈ Omega,
      tensorFourierCoeff
        (tensorSubmoduleProjection (tensorCommonPFamilySpace xi.val b b') u) X ^ 2) ≤
      Probability.avg (fun x => u x ^ 2) := by
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ X ∈ Omega, tensorFourierCoeff u X ^ 2 := by
      apply Finset.sum_le_sum
      intro X hX
      simp_rw [tensorFourierCoeff_tensorSubmoduleProjection]
      by_cases hex : ∃ xi : NonzeroVector p, X ∈ tensorCommonPFamilySpace xi.val b b'
      · obtain ⟨xi, hxi⟩ := hex
        rw [Finset.sum_eq_single xi]
        · simp [hxi]
        · intro eta _ heta
          have hn : X ∉ tensorCommonPFamilySpace eta.val b b' := by
            intro he
            have hr := rankQ_le_two_of_mem_tensorCommonPFamilySpace_inter
              xi.val eta.val xi.property eta.property
              (fun hh => heta (Subtype.ext hh.symm)) b b' X hxi he
            exact (not_le_of_gt (hOmega X hX)) hr
          simp [hn]
        · simp
      · have hn (xi : NonzeroVector p) :
            X ∉ tensorCommonPFamilySpace xi.val b b' := fun h => hex ⟨xi, h⟩
        simp [hn, sq_nonneg]
    _ ≤ Probability.avg (fun x => u x ^ 2) := by
      rw [tensorFourier_parseval]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => sq_nonneg _)

/-- The whole guarded common-P aggregate is bounded by the square function
of complete row sums and the original strip square function. The signed
family split is applied before the sole quadratic inequality. -/
theorem tensorCommonP_guarded_energy_le_fullRow_squareFunction {p q r : ℕ}
    (f : TensorSpace p q r → ℝ) (Omega : Finset (TensorSpace p q r))
    (hOmega : ∀ X ∈ Omega, 2 < (tensorFlattenV p q r X).rank) :
    let g := fun (a : Fin p → F2) (b : NonzeroVector q) =>
      elevatedSoftTensorProjection 5 Finset.univ
        (tensorSubmoduleProjection (tensorStrip a b.val) f)
    let family := fun (xi : NonzeroVector p) (b b' : NonzeroVector q) =>
      tensorSubmoduleProjection (tensorCommonPFamilySpace xi.val b b')
        (fun x => ∑ a : Fin p → F2, g a b x * g (a + xi.val) b' x)
    (∑ b : NonzeroVector q, ∑ b' : NonzeroVector q, if b ≠ b' then
      ∑ xi : NonzeroVector p, ∑ X ∈ Omega, tensorFourierCoeff (family xi b b') X ^ 2
      else 0) ≤
      2 * Probability.avg (fun x => (∑ b : NonzeroVector q, tensorFullRowFamily b f x ^ 2)^2) +
      2 * Probability.avg (fun x => (∑ a : NonzeroVector p, ∑ b : NonzeroVector q,
        g a.val b x ^ 2)^2) := by
  dsimp only
  let g := fun (a : Fin p → F2) (b : NonzeroVector q) =>
    elevatedSoftTensorProjection 5 Finset.univ
      (tensorSubmoduleProjection (tensorStrip a b.val) f)
  let family := fun (xi : NonzeroVector p) (b b' : NonzeroVector q) =>
    tensorSubmoduleProjection (tensorCommonPFamilySpace xi.val b b')
      (fun x => ∑ a : Fin p → F2, g a b x * g (a + xi.val) b' x)
  change (∑ b : NonzeroVector q, ∑ b' : NonzeroVector q, if b ≠ b' then
    ∑ xi : NonzeroVector p, ∑ X ∈ Omega, tensorFourierCoeff (family xi b b') X ^ 2
    else 0) ≤ _
  have hrestrict (u : TensorSpace p q r → ℝ) :
      (∑ X ∈ Omega, tensorFourierCoeff u X ^ 2) ≤ Probability.avg (fun x => u x ^ 2) := by
    rw [tensorFourier_parseval]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => sq_nonneg _)
  have hpair (b b' : NonzeroVector q) :
      (∑ xi : NonzeroVector p, ∑ X ∈ Omega, tensorFourierCoeff (family xi b b') X ^ 2) ≤
      2 * Probability.avg (fun x => (tensorFullRowFamily b f x * tensorFullRowFamily b' f x)^2) +
      2 * ∑ xi : NonzeroVector p, Probability.avg (fun x => (g xi.val b x * g xi.val b' x)^2) := by
    let u := fun x => tensorFullRowFamily b f x * tensorFullRowFamily b' f x
    let v := fun (xi : NonzeroVector p) x => g xi.val b x * g xi.val b' x
    let w := fun (xi : NonzeroVector p) =>
      tensorSubmoduleProjection (tensorCommonPFamilySpace xi.val b b') u
    have hpoint (xi : NonzeroVector p) (X : TensorSpace p q r) (hX : X ∈ Omega) :
        tensorFourierCoeff (family xi b b') X ^ 2 ≤
        2 * tensorFourierCoeff (w xi) X ^ 2 + 2 * tensorFourierCoeff (v xi) X ^ 2 := by
      by_cases ha : X ∈ tensorCommonPFamilySpace xi.val b b'
      · have he := tensorFullRowFamily_coefficient_split xi.val xi.property b b' f X
          (hOmega X hX) ha
        change tensorFourierCoeff u X = tensorFourierCoeff (family xi b b') X +
          tensorFourierCoeff (v xi) X at he
        have hw : tensorFourierCoeff (w xi) X = tensorFourierCoeff u X := by
          dsimp only [w]
          rw [tensorFourierCoeff_tensorSubmoduleProjection]
          simp [ha]
        rw [hw, he]
        nlinarith only [sq_nonneg
          (tensorFourierCoeff (family xi b b') X + 2 * tensorFourierCoeff (v xi) X)]
      · have hz : tensorFourierCoeff (family xi b b') X = 0 := by
          dsimp only [family]
          rw [tensorFourierCoeff_tensorSubmoduleProjection]
          simp [ha]
        rw [hz]
        norm_num only [zero_pow]
        positivity
    have ht := Finset.sum_le_sum (fun xi (_ : xi ∈ Finset.univ) =>
      Finset.sum_le_sum (fun X (hX : X ∈ Omega) => hpoint xi X hX))
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at ht
    have hw := tensorCommonPFamilySpace_guarded_bessel b b' u Omega hOmega
    have hv := Finset.sum_le_sum (fun xi (_ : xi ∈ Finset.univ) => hrestrict (v xi))
    change (∑ xi : NonzeroVector p, ∑ X ∈ Omega, tensorFourierCoeff (w xi) X ^ 2) ≤
      Probability.avg (fun x => u x ^ 2) at hw
    change _ ≤ 2 * Probability.avg (fun x => u x ^ 2) +
      2 * ∑ xi : NonzeroVector p, Probability.avg (fun x => v xi x ^ 2)
    linarith
  have htotal :
      (∑ b : NonzeroVector q, ∑ b' : NonzeroVector q, if b ≠ b' then
        ∑ xi : NonzeroVector p, ∑ X ∈ Omega, tensorFourierCoeff (family xi b b') X ^ 2
        else 0) ≤
      ∑ b : NonzeroVector q, ∑ b' : NonzeroVector q,
        (2 * Probability.avg (fun x => (tensorFullRowFamily b f x * tensorFullRowFamily b' f x)^2) +
        2 * ∑ xi : NonzeroVector p, Probability.avg (fun x => (g xi.val b x * g xi.val b' x)^2)) := by
    apply Finset.sum_le_sum
    intro b _
    apply Finset.sum_le_sum
    intro b' _
    by_cases hbb : b ≠ b'
    · exact (ite_eq_left hbb).trans_le (hpair b b')
    · simp only [hbb, ite_false]
      exact add_nonneg
        (mul_nonneg (by norm_num) (Probability.avg_nonneg (fun _ => sq_nonneg _)))
        (mul_nonneg (by norm_num)
          (Finset.sum_nonneg (fun _ _ => Probability.avg_nonneg (fun _ => sq_nonneg _))))
  have hfull :
      (∑ b : NonzeroVector q, ∑ b' : NonzeroVector q,
        Probability.avg (fun x => (tensorFullRowFamily b f x * tensorFullRowFamily b' f x)^2)) =
      Probability.avg (fun x => (∑ b : NonzeroVector q, tensorFullRowFamily b f x ^ 2)^2) := by
    calc
      _ = Probability.avg (fun x => ∑ b : NonzeroVector q, ∑ b' : NonzeroVector q,
          (tensorFullRowFamily b f x * tensorFullRowFamily b' f x)^2) := by
        simp_rw [Probability.avg_sum_comm]
      _ = _ := by
        congr 1
        funext x
        simp_rw [mul_pow]
        rw [← Finset.sum_mul_sum, ← pow_two]
  have hdiag :
      (∑ b : NonzeroVector q, ∑ b' : NonzeroVector q, ∑ xi : NonzeroVector p,
        Probability.avg (fun x => (g xi.val b x * g xi.val b' x)^2)) ≤
      Probability.avg (fun x => (∑ a : NonzeroVector p, ∑ b : NonzeroVector q, g a.val b x ^ 2)^2) := by
    calc
      _ = Probability.avg (fun x => ∑ b : NonzeroVector q, ∑ b' : NonzeroVector q,
          ∑ xi : NonzeroVector p, (g xi.val b x * g xi.val b' x)^2) := by
        simp_rw [Probability.avg_sum_comm]
      _ ≤ _ := by
        apply Probability.avg_le_avg
        intro x
        calc
          _ = ∑ b : NonzeroVector q, ∑ xi : NonzeroVector p, ∑ b' : NonzeroVector q,
              (g xi.val b x * g xi.val b' x)^2 := by
            apply Finset.sum_congr rfl
            intro b _
            rw [Finset.sum_comm]
          _ = ∑ xi : NonzeroVector p, ∑ b : NonzeroVector q, ∑ b' : NonzeroVector q,
              (g xi.val b x * g xi.val b' x)^2 := by rw [Finset.sum_comm]
          _ = ∑ xi : NonzeroVector p, (∑ b : NonzeroVector q, g xi.val b x ^ 2)^2 := by
            apply Finset.sum_congr rfl
            intro xi _
            simp_rw [mul_pow]
            rw [← Finset.sum_mul_sum, ← pow_two]
          _ ≤ _ := Finset.sum_sq_le_sq_sum_of_nonneg
            (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at htotal
  rw [hfull] at htotal
  change _ ≤ 2 * Probability.avg (fun x => (∑ b : NonzeroVector q, tensorFullRowFamily b f x ^ 2)^2) +
    2 * Probability.avg (fun x => (∑ a : NonzeroVector p, ∑ b : NonzeroVector q, g a.val b x ^ 2)^2)
  linarith

end Grassmann.BilinearForms
