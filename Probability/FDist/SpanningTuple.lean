import ForMathlib.LinearAlgebra.IndependentRows
import ForMathlib.LinearAlgebra.LinearFiber
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Probability.FDist.Uniform

/-!
# Spanning probabilities of finite tuples

The image of a uniformly chosen tuple under a surjective linear map spans its
target with the same probability as a uniform matrix has independent rows.
-/

namespace Probability.FDist

noncomputable section

theorem uniform_prob_eq_natCard_div {α : Type*} [Fintype α] [Nonempty α]
    (P : α → Prop) [DecidablePred P] :
    (uniform α).prob P = (Nat.card {a : α // P a} : ℝ) / (Nat.card α : ℝ) := by
  rw [uniform_prob_eq_average_indicator]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, mul_one]

variable {K E J : Type*} [Field K] [Fintype K]
  [AddCommGroup E] [Module K E] [AddCommGroup J] [Module K J]

/-- The probability that the `g`-images of `b` uniform vectors in `E` span `J` equals the
probability that a uniform `dim J × b` matrix has independent rows. -/
theorem spanning_tuple_probability_eq [Fintype E] [Fintype J]
    (g : E →ₗ[K] J) (hgsurj : Function.Surjective g) {b : ℕ} :
    (Nat.card {t : Fin b → E //
        Submodule.span K (Set.range (fun k => g (t k))) = ⊤} : ℝ) /
        (Nat.card E : ℝ) ^ b =
      (Nat.card {M : Matrix (Fin (Module.finrank K J)) (Fin b) K //
        LinearIndependent K (fun i => M i)} : ℝ) /
        (Fintype.card K : ℝ) ^ (Module.finrank K J * b) := by
  classical
  letI : Fintype (LinearMap.ker g) := Fintype.ofFinite _
  have hR : LinearMap.range g = (⊤ : Submodule K J) := LinearMap.range_eq_top.2 hgsurj
  have hcount := ForMathlib.card_spanPreimage (m := b) g (⊤ : Submodule K J)
    (by simpa [hR])
  rw [ForMathlib.card_spanning_tuples_top_eq (K := K) (J := J) (b := b)] at hcount
  have hdim := LinearMap.finrank_range_add_finrank_ker g
  rw [hR] at hdim
  have hE : Nat.card E = Fintype.card K ^ Module.finrank K E := by
    simp only [Nat.card_eq_fintype_card]
    exact Module.card_eq_pow_finrank (K := K)
  have hker : Nat.card (LinearMap.ker g) = Fintype.card K ^
      Module.finrank K (LinearMap.ker g) := by
    simp only [Nat.card_eq_fintype_card]
    exact Module.card_eq_pow_finrank (K := K)
  have hdim' : Module.finrank K J + Module.finrank K (LinearMap.ker g) =
      Module.finrank K E := by
    simpa using hdim
  have hcancel : (Nat.card E : ℝ) ^ b =
      ((Nat.card (LinearMap.ker g) : ℝ) ^ b) *
        ((Fintype.card K : ℝ) ^ (Module.finrank K J * b)) := by
    rw [hE, hker, Nat.cast_pow, Nat.cast_pow, ← hdim', pow_add, mul_pow]
    rw [← pow_mul]
    ring
  rw [hcount, Nat.cast_mul, hcancel]
  have hkerpos : (0 : ℝ) < Nat.card (LinearMap.ker g) := Nat.cast_pos.mpr (Nat.card_pos)
  rw [Nat.cast_pow, mul_div_mul_left _ _ (pow_ne_zero b (ne_of_gt hkerpos))]

/-- The exact spanning probability of a tuple after a surjective linear map. -/
theorem uniform_prob_span_image_eq_prod [Fintype E] [Fintype J]
    (g : E →ₗ[K] J) (hg : Function.Surjective g) {b : ℕ} :
    letI := Classical.decPred
      (fun t : Fin b → E => Submodule.span K (Set.range (fun i => g (t i))) = ⊤)
    (uniform (Fin b → E)).prob
        (fun t => Submodule.span K (Set.range (fun i => g (t i))) = ⊤) =
      ∏ i ∈ Finset.range (Module.finrank K J),
        (1 - (Fintype.card K : ℝ) ^ i / (Fintype.card K : ℝ) ^ b) := by
  classical
  rw [uniform_prob_eq_natCard_div, Nat.card_pi]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow]
  rw [spanning_tuple_probability_eq g hg, ForMathlib.independent_row_density_eq_prod]

end

end Probability.FDist
