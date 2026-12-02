import Probability.FDist.MapBind
import Probability.FDist.Uniform
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Data.Fintype.Card

/-!
# Uniform finite-field linear forms

A linear form with a nonzero coefficient sends the uniform distribution on a finite vector
space to the uniform distribution on the field. Translation in that coordinate bijects
the fibres of any two outputs.
-/

namespace Probability.FDist

noncomputable section

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [Fintype K]

theorem uniform_map_sum_mul (c : ι → K) {i : ι} (hi : c i ≠ 0) :
    (uniform (ι → K)).map (fun x => ∑ j, c j * x j) = uniform K := by
  classical
  let L (x : ι → K) := ∑ j, c j * x j
  let ν := (uniform (ι → K)).map L
  have hconst (t s : K) : ν.p t = ν.p s := by
    let δ : ι → K := Pi.single i ((s - t) / c i)
    let e := Equiv.addRight δ
    have hshift (x : ι → K) : L (e x) = L x + (s - t) := by
      have hδ : L δ = s - t := by
        unfold L
        rw [Finset.sum_eq_single i]
        · simp [δ, mul_div_cancel₀ _ hi]
        · intro j _ hji
          simp [δ, Pi.single_eq_of_ne hji]
        · simp
      change L (x + δ) = _
      have hadd : L (x + δ) = L x + L δ := by
        simp only [L, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      rw [hadd, hδ]
    have hf (x : ι → K) : L x = t ↔ L (e x) = s := by
      rw [hshift]
      constructor <;> intro h
      · rw [h]
        ring
      · linear_combination h
    change ((uniform (ι → K)).map L).p t = ((uniform (ι → K)).map L).p s
    rw [map_apply, map_apply]
    unfold probNNReal
    refine Fintype.sum_equiv e _ _ fun x => ?_
    rw [uniform_apply, uniform_apply]
    simp only [hf]
  apply FDist.ext
  intro t
  change ν.p t = (uniform K).p t
  rw [uniform_apply, ← one_div]
  symm
  refine (div_eq_iff (by positivity : (Fintype.card K : NNReal) ≠ 0)).2 ?_
  calc
    1 = ∑ x, ν.p x := ν.mass_one.symm
    _ = ∑ _ : K, ν.p t := Finset.sum_congr rfl fun x _ => hconst x t
    _ = ν.p t * Fintype.card K := by simp [nsmul_eq_mul, mul_comm]

theorem uniform_prob_sum_mul_eq [DecidableEq K] (c : ι → K) {i : ι} (hi : c i ≠ 0) (t : K) :
    (uniform (ι → K)).prob (fun x => (∑ j, c j * x j) = t) = 1 / Fintype.card K := by
  classical
  unfold prob
  rw [← map_apply, uniform_map_sum_mul c hi, uniform_apply]
  simp [one_div]

end

end Probability.FDist
