import Probability.Average.Basic
import Grassmann.BilinearForms.Fiber.Strip.AffineStripIncidence
import Grassmann.BilinearForms.Fiber.AffineStripExponents

/-! The uniform affine-strip density bound, Lemma 5.1 equation (5.2). -/

noncomputable section

namespace Grassmann.BilinearForms.AffineStrips

open Grassmann.BilinearForms Boolean
open Classical

/-- Uniform rank-one incidence on every affine translate of the actual strip. -/
theorem affineStrip_rankOne_density_le {p q r s : ℕ}
    (a : Fin p → F2) (ha : a ≠ 0) (b : Fin q → F2) (hb : b ≠ 0)
    (C : TensorSpace p q r) (hs : 3 ≤ s) (hp : s ≤ p) (hq : s ≤ q) (hr : s ≤ r) :
    Probability.avg (fun A : tensorStrip (r := r) a b =>
      if IsPartitionRankAtMostOne (C + A.1) then (1 : ℝ) else 0) ≤
      5 / (2 : ℝ) ^ (s * (s - 1)) := by
  let S := tensorStrip (r := r) a b
  let Z := {A : S // IsPartitionRankAtMostOne (C + A.1)}
  let Y := {A : TensorSpace p q r // A - C ∈ S ∧ IsPartitionRankAtMostOne A}
  let embed : Z → Y := fun A => ⟨C + A.1.1, by
    constructor
    · have heq : C + A.1.1 - C = A.1.1 := by abel
      rw [heq]
      exact A.1.2
    · exact A.2⟩
  have hinj : Function.Injective embed := by
    intro A B hAB
    apply Subtype.ext
    apply Subtype.ext
    exact add_left_cancel (congrArg Subtype.val hAB)
  have hcount : Nat.card Z ≤
      2 ^ (q * r) + 2 ^ (p + r) + 2 ^ (p * r) + 2 ^ (q + r) +
        2 ^ (p + q + r - 1) := by
    have hc := Fintype.card_le_of_injective embed hinj
    have hcut := affineStrip_rankOne_card_le a ha b hb C
    simp only [← Nat.card_eq_fintype_card] at hc hcut
    exact hc.trans hcut
  rw [Probability.avg_dite_indicator]
  have hnum : ((Finset.univ.filter (fun A : S =>
      IsPartitionRankAtMostOne (C + A.1))).card : ℝ) ≤
      (2 : ℝ) ^ (q * r) + 2 ^ (p + r) + 2 ^ (p * r) +
        2 ^ (q + r) + 2 ^ (p + q + r - 1) := by
    simp only [Nat.card_eq_fintype_card, Z, Fintype.card_subtype] at hcount
    exact_mod_cast hcount
  rw [card_tensorStrip a ha b hb, Nat.cast_pow, Nat.cast_ofNat]
  exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
    (affineStrip_count_bound_normalized hs hp hq hr)

end Grassmann.BilinearForms.AffineStrips
