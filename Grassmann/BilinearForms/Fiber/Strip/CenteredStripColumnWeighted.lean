import Probability.Average.Basic
import Probability.Average.Lemmas
import Grassmann.BilinearForms.Fiber.Strip.CenteredStripWeighted

/-! CSF (D),(E),(F) on the column side, with the actual P-cut baseline. -/

noncomputable section
namespace Grassmann.BilinearForms
open Grassmann.BilinearForms Boolean AffineStrips Classical
open scoped BigOperators

/-- The complete P-flattening rank-one projection, including its constant mode. -/
def tensorRowRankOneProjection {p q r : ℕ} (f : TensorSpace p q r → ℝ)
    (x : TensorSpace p q r) : ℝ :=
  Probability.avg f + ∑ a : NonzeroVector p,
    (tensorSubmoduleProjection (tensorStrip a.val 0) f x - Probability.avg f)

/-- An off-row axis meets the strip only along the column intersection. -/
theorem tensorStrip_inf_other_row {p q r : ℕ}
    (a a' : NonzeroVector p) (haa' : a ≠ a') (b : Fin q → F2) :
    tensorStrip (r := r) a.val b ⊓ tensorStrip a'.val 0 =
      tensorStrip 0 b ⊓ tensorStrip a'.val 0 := by
  ext A
  constructor
  · rintro ⟨hS, hR⟩
    refine ⟨?_, hR⟩
    obtain ⟨B, rfl⟩ := (mem_tensorStrip_row_iff _ _).mp hR
    exact (tensorOfU_mem_tensorStrip_iff_column a' a haa'.symm b B).mp hS
  · rintro ⟨hC, hR⟩
    refine ⟨?_, hR⟩
    rw [← tensorStrip_sup_axes]
    exact Submodule.mem_sup_right hC

/-- Off-row baseline terms cancel before the column Bessel inequality. -/
theorem tensorRowRankOneProjection_baseline {p q r : ℕ}
    (a : NonzeroVector p) (b : NonzeroVector q)
    (f : TensorSpace p q r → ℝ) (x) :
    tensorSubmoduleProjection (tensorStrip a.val b.val) (tensorRowRankOneProjection f) x -
      tensorSubmoduleProjection (tensorStrip 0 b.val) (tensorRowRankOneProjection f) x =
    tensorSubmoduleProjection (tensorStrip a.val 0) f x -
      tensorSubmoduleProjection (tensorStrip a.val 0 ⊓ tensorStrip 0 b.val) f x := by
  unfold tensorRowRankOneProjection
  rw [tensorSubmoduleProjection_add, tensorSubmoduleProjection_add,
    tensorSubmoduleProjection_sum, tensorSubmoduleProjection_sum]
  simp only [tensorSubmoduleProjection_sub, tensorSubmoduleProjection_const,
    tensorSubmoduleProjection_inter, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single a]
  · have hR : tensorStrip (q := q) (r := r) a.val 0 ≤ tensorStrip a.val b.val := by
      rw [← tensorStrip_sup_axes a.val b.val]
      exact le_sup_left
    rw [inf_eq_right.mpr hR, inf_comm (tensorStrip 0 b.val)]
    ring
  · intro a' _ ha'
    rw [tensorStrip_inf_other_row a a' (Ne.symm ha') b.val]
    ring
  · simp

/-- The full column conditional energy keeps the projection of the baseline square. -/
theorem tensorCenteredColumnEnergy_le_conditional_rankOne {p q r : ℕ}
    (b : NonzeroVector q) (f : TensorSpace p q r → ℝ)
    (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) (x) :
    tensorCenteredColumnEnergy b f x ≤
      2 * tensorSubmoduleProjection (tensorStrip 0 b.val) f x +
      2 * tensorSubmoduleProjection (tensorStrip 0 b.val)
        (fun y => tensorRowRankOneProjection f y ^ 2) x := by
  let C : Submodule F2 (TensorSpace p q r) := tensorStrip 0 b.val
  let S (a : NonzeroVector p) : Submodule F2 (TensorSpace p q r) := tensorStrip a.val b.val
  let h (a : NonzeroVector p) (y : TensorSpace p q r) :=
    tensorSubmoduleProjection (S a) f y - tensorSubmoduleProjection C f y
  let l (a : NonzeroVector p) (y : TensorSpace p q r) :=
    tensorSubmoduleProjection (S a) (tensorRowRankOneProjection f) y -
      tensorSubmoduleProjection C (tensorRowRankOneProjection f) y
  have hCS (a) : C ≤ S a := by
    dsimp [C, S]
    rw [← tensorStrip_sup_axes a.val b.val]
    exact le_sup_right
  have hinter (a a') (haa' : a ≠ a') : S a ⊓ S a' = C :=
    tensorStrip_inf_same_right a a' haa' b.val
  have hbf := tensorSubmoduleProjection_conditional_bessel C S hCS hinter f x
  have hbp := tensorSubmoduleProjection_conditional_bessel C S hCS hinter
    (tensorRowRankOneProjection f) x
  have hk (a) (y) : tensorCenteredStripProjection a b f y = h a y - l a y := by
    dsimp [h, l, S, C]
    rw [tensorRowRankOneProjection_baseline]
    unfold tensorCenteredStripProjection
    rw [tensorMixedFamilyProjection_eq, tensorStrip_sup_axes]
    ring
  have hpoint (y) : (∑ a : NonzeroVector p, tensorCenteredStripProjection a b f y ^ 2) ≤
      2 * (∑ a, h a y ^ 2) + 2 * (∑ a, l a y ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro a _
    rw [hk]
    nlinarith only [sq_nonneg (h a y + l a y)]
  have hp := tensorSubmoduleProjection_mono C _ _ hpoint x
  simp only [tensorSubmoduleProjection_add, tensorSubmoduleProjection_const_mul,
    tensorSubmoduleProjection_sum] at hp
  have hpf := tensorSubmoduleProjection_mono C (fun y => f y ^ 2) f
    (fun y => by nlinarith only [(hf y).1, (hf y).2]) x
  change (∑ a, tensorSubmoduleProjection C (fun y => h a y ^ 2) x) ≤
    tensorSubmoduleProjection C (fun y => f y ^ 2) x -
      (tensorSubmoduleProjection C f x) ^ 2 at hbf
  change (∑ a, tensorSubmoduleProjection C (fun y => l a y ^ 2) x) ≤
    tensorSubmoduleProjection C (fun y => tensorRowRankOneProjection f y ^ 2) x -
      (tensorSubmoduleProjection C (tensorRowRankOneProjection f) x) ^ 2 at hbp
  change tensorSubmoduleProjection C
    (fun y => ∑ a, tensorCenteredStripProjection a b f y ^ 2) x ≤ _
  rw [tensorSubmoduleProjection_sum]
  nlinarith only [hp, hbf, hbp, hpf, sq_nonneg (tensorSubmoduleProjection C f x),
    sq_nonneg (tensorSubmoduleProjection C (tensorRowRankOneProjection f) x)]

/-- Distinct singleton columns give independent conditional functions. -/
theorem tensorColumnProjection_independent {p q r : ℕ}
    (b b' : NonzeroVector q) (hbb' : b ≠ b') (f g : TensorSpace p q r → ℝ) :
    Probability.avg (fun x => tensorSubmoduleProjection (tensorStrip 0 b.val) f x *
      tensorSubmoduleProjection (tensorStrip 0 b'.val) g x) = Probability.avg f * Probability.avg g := by
  rw [tensorSubmoduleProjection_selfAdjoint]
  simp_rw [tensorSubmoduleProjection_inter, tensorStrip_column_inf_column b b' hbb',
    tensorSubmoduleProjection_bot]
  simp_rw [mul_comm (f _) (Probability.avg g)]
  rw [Probability.avg_mul_left, mul_comm]

/-- The conditioned column means sum to the same actual centered frame mass. -/
theorem tensorCenteredColumnEnergy_sum_avg {p q r : ℕ} (f : TensorSpace p q r → ℝ) :
    (∑ b : NonzeroVector q, Probability.avg (tensorCenteredColumnEnergy b f)) =
      Probability.avg (tensorCenteredSquareFunction f) := by
  unfold tensorCenteredColumnEnergy tensorCenteredSquareFunction
  simp_rw [tensorSubmoduleProjection_avg, Probability.avg_sum_comm]
  rw [Finset.sum_comm]

/-- Off-diagonal column correlations cost the square of the genuine total mass. -/
theorem tensorCenteredColumnEnergy_sum_second_moment_le {p q r : ℕ}
    (f : TensorSpace p q r → ℝ) :
    Probability.avg (fun x => (∑ a : NonzeroVector q, tensorCenteredColumnEnergy a f x)^2) ≤
      (∑ a : NonzeroVector q, Probability.avg (fun x => tensorCenteredColumnEnergy a f x ^ 2)) +
      Probability.avg (tensorCenteredSquareFunction f)^2 := by
  let V := fun a : NonzeroVector q => tensorCenteredColumnEnergy a f
  have hpair (a b : NonzeroVector q) : Probability.avg (fun x => V a x * V b x) ≤
      (if a = b then Probability.avg (fun x => V a x ^ 2) else 0) + Probability.avg (V a) * Probability.avg (V b) := by
    by_cases hab : a = b
    · subst b
      simp only [ite_true, ← pow_two]
      linarith only [sq_nonneg (Probability.avg (V a))]
    · rw [ite_eq_right hab]
      dsimp [V, tensorCenteredColumnEnergy]
      rw [tensorColumnProjection_independent a b hab,
        tensorSubmoduleProjection_avg, tensorSubmoduleProjection_avg, zero_add]
  have hs := Finset.sum_le_sum (fun a (_ : a ∈ Finset.univ) =>
    Finset.sum_le_sum (fun b (_ : b ∈ Finset.univ) => hpair a b))
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    ← Finset.mul_sum, ← Finset.sum_mul] at hs
  have hleft : Probability.avg (fun x => (∑ a, V a x)^2) =
      ∑ a, ∑ b, Probability.avg (fun x => V a x * V b x) := by
    simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
    rw [Probability.avg_sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Probability.avg_sum_comm]
    simp only [mul_comm]
  rw [hleft]
  change _ ≤ (∑ a, Probability.avg (fun x => V a x ^ 2)) + _
  rw [← tensorCenteredColumnEnergy_sum_avg f, pow_two]
  exact hs

/-- CSF (F), before the scalar rank-one fourth moment is applied. -/
theorem tensorCenteredColumnEnergy_weighted_le {p q r : ℕ}
    (f : TensorSpace p q r → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (Delta : ℝ) (hcol : ∀ (a : NonzeroVector q) x,
      tensorFiberDensity (tensorStrip 0 a.val) f x ≤ Delta) :
    (∑ a : NonzeroVector q, Probability.avg (fun x => tensorCenteredColumnEnergy a f x ^ 2)) ≤
      4 * Delta * Probability.avg (tensorCenteredSquareFunction f) +
      Probability.avg (tensorCenteredSquareFunction f)^2 +
      4 * Probability.avg (fun x => tensorRowRankOneProjection f x ^ 4) := by
  let V := fun a : NonzeroVector q => tensorCenteredColumnEnergy a f
  let Q := tensorRowRankOneProjection f
  have hv (a : NonzeroVector q) (x) : 0 ≤ V a x :=
    tensorSubmoduleProjection_nonneg _ _ (fun y => Finset.sum_nonneg (fun b _ => sq_nonneg _)) x
  have hfix (a : NonzeroVector q) (x) :
      tensorSubmoduleProjection (tensorStrip 0 a.val) (V a) x = V a x :=
    tensorSubmoduleProjection_nested _ _ le_rfl _ x
  have hpoint (a : NonzeroVector q) (x) : V a x ^ 2 ≤
      2 * Delta * V a x + 2 * (V a x *
        tensorSubmoduleProjection (tensorStrip 0 a.val) (fun y => Q y ^ 2) x) := by
    have he := tensorCenteredColumnEnergy_le_conditional_rankOne a f hf x
    have hd := hcol a x
    rw [← tensorSubmoduleProjection_eq_fiberDensity] at hd
    dsimp [V, Q]
    nlinarith only [he, hd, hv a x]
  have hweighted (a : NonzeroVector q) : Probability.avg (fun x => V a x ^ 2) ≤
      2 * Delta * Probability.avg (V a) + 2 * Probability.avg (fun x => Q x ^ 2 * V a x) := by
    have h := Probability.avg_le_avg (hpoint a)
    rw [Probability.avg_add, Probability.avg_mul_left, Probability.avg_mul_left] at h
    have hc : Probability.avg (fun x => V a x *
        tensorSubmoduleProjection (tensorStrip 0 a.val) (fun y => Q y ^ 2) x) =
        Probability.avg (fun x => Q x ^ 2 * V a x) := by
      rw [← tensorSubmoduleProjection_selfAdjoint]
      simp_rw [hfix, mul_comm (V a _) (Q _ ^ 2)]
    rw [hc] at h
    exact h
  have hs := Finset.sum_le_sum (fun a (_ : a ∈ Finset.univ) => hweighted a)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    tensorCenteredColumnEnergy_sum_avg] at hs
  have hcross : (∑ a, Probability.avg (fun x => Q x ^ 2 * V a x)) =
      Probability.avg (fun x => Q x ^ 2 * ∑ a, V a x) := by
    simp_rw [Finset.mul_sum]
    rw [Probability.avg_sum_comm]
  rw [hcross] at hs
  have hy := Probability.avg_le_avg (fun x : TensorSpace p q r =>
    show 2 * (Q x ^ 2 * ∑ a, V a x) ≤
      (1 / 2 : ℝ) * (∑ a, V a x)^2 + 2 * Q x ^ 4 by
        nlinarith only [sq_nonneg ((∑ a, V a x) - 2 * Q x ^ 2)])
  rw [Probability.avg_mul_left, Probability.avg_add, Probability.avg_mul_left, Probability.avg_mul_left] at hy
  have hsecond := tensorCenteredColumnEnergy_sum_second_moment_le f
  dsimp [V, Q] at hs hy
  nlinarith only [hs, hy, hsecond]


end Grassmann.BilinearForms
