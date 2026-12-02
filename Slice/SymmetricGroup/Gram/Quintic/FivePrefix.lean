import Probability.Average.SquaredSums
import Slice.SymmetricGroup.Gram.Quintic.FourPrefix
import Slice.SymmetricGroup.PermutationDimension

/-!
# Degree-six analytic influences at five pairs

After removing the parts that use at most four prefix coordinates, the quintic and sextic
layers on a five-pair fiber leave a constant and a normalized linear function. Their
orthogonality bounds both full-head parts by the second moment of their sum.
-/

open Finset Probability
open scoped BigOperators

noncomputable section

namespace Slice.SymmetricGroup

open AnalyticContraction

/-- On a prefix of size at most six, the sum of the original quintic and sextic layers has
small conditional second moment. This bound preserves the sign of the cross term. -/
theorem original_quintic_sextic_prefix_sum_le {s n : ℕ} (hn : 2^114 < n) (hs : s ≤ 6)
    (F : Equiv.Perm (Fin n) → ℝ) (a : ∀ j, CoefficientArray j n)
    (hrep : IsLayeredNormalizedRepresentation 6 F a)
    {ε : ℝ} (hpr : IsPseudoRandomPerm 6 ε F) (R V : OrderedTuple s n) :
    meanSquare (fun π => coefficientRepresentation (a 5) (prefixExtendPermutation R V π) +
      coefficientRepresentation (a 6) (prefixExtendPermutation R V π)) ≤ (2 : ℝ)^110 * ε := by
  let X (j : ℕ) (π : Equiv.Perm (Fin (n-s))) := coefficientRepresentation (a j)
    (prefixExtendPermutation R V π)
  have h456 := original_quartic_higher_prefix_sum_sq_le (by decide : 5 ≤ 6) hn hs F a hrep hpr R V
  have h4 := original_quartic_layer_prefix_le (by decide : 6 ≤ 6) hn hs F a hrep hpr R V
  rw [permCondSq_eq_prefix_complement_mean] at h456 h4
  have h456' : meanSquare (fun π => X 4 π + (X 5 π + X 6 π)) ≤ (2 : ℝ)^63 * ε := by
    simpa [meanSquare, avg, X, sum_range_succ] using h456
  have h4' : meanSquare (X 4) ≤ (2 : ℝ)^108 * ε := by
    simpa [meanSquare, avg, X] using h4
  have hε : 0 ≤ ε := by
    have h := (meanSquare_nonneg (X 4)).trans h4'
    exact nonneg_of_mul_nonneg_right h (by positivity)
  have hcancel (π : Equiv.Perm (Fin (n-s))) : X 4 π + (X 5 π + X 6 π) - X 4 π =
      X 5 π + X 6 π := by ring
  have hsub := meanSquare_sub_le (fun π => X 4 π + (X 5 π + X 6 π)) (X 4)
  simp_rw [hcancel] at hsub
  refine hsub.trans ((mul_le_mul_of_nonneg_left (add_le_add h456' h4') (by norm_num)).trans ?_)
  norm_num
  linarith only [hε]

/-- Small second moments for the fixed-head parts of the original quintic and sextic
layers that use at most four head coordinates. -/
theorem original_high_proper_head_secondMoment_le {h t s n : ℕ}
    (hh : h ≤ 4) (hdeg : 5 ≤ h+t) (hmax : h+t ≤ 6) (hs : s ≤ 6) (hn : 2^114 < n)
    (F : Equiv.Perm (Fin n) → ℝ) (a : ∀ j, CoefficientArray j n)
    (hrep : IsLayeredNormalizedRepresentation 6 F a)
    {ε : ℝ} (hpr : IsPseudoRandomPerm 6 ε F) (R V : OrderedTuple s n) :
    meanSquare (coefficientRepresentation (coefficientPrefixPart (h := h) (k := t)
      (a (h+t)) R V)) ≤ (if h ≤ 3 then (2 : ℝ)^106 else (2 : ℝ)^8 *
        (s.descFactorial 4 : ℝ) * (2 : ℝ)^116) * ε := by
  classical
  have hn' : 2^113 + 12 ≤ n := by norm_num at hn ⊢; omega
  have hm : 2^113 ≤ n-s := by omega
  have hε : 0 ≤ ε := by
    let R0 : OrderedTuple 0 n := ⟨Fin.elim0, fun i => Fin.elim0 i⟩
    have h := permCondSq_le_of_pseudoRandomPerm (by decide : 0 ≤ 6)
      (by norm_num at hn'; omega : 6 ≤ n) hpr R0 R0
    exact (show 0 ≤ permCondSq F R0 R0 by unfold permCondSq; positivity).trans h
  refine (coefficientPrefixPart_secondMoment_le_small_degree (by omega : 1 ≤ t)
    hmax hs hm (by omega : n ≤ 2*(n-s)) (a (h+t)) (hrep.1 (h+t)) R V).trans ?_
  by_cases hshort : h ≤ 3
  · rw [ite_eq_left hshort]
    have hb : (∑ H : OrderedTuple h s, permAnalyticInfluenceLayer (Nat.le_add_right h t) (a (h+t))
        ⟨fun i => R.val (H.val i), R.property.comp H.property⟩
        ⟨fun i => V.val (H.val i), V.property.comp H.property⟩) ≤
        (Fintype.card (OrderedTuple h s) : ℝ) * (4147200*((2 : ℝ)^68*ε)) := by
      simpa only [sum_const, card_univ, nsmul_eq_mul] using
        (sum_le_sum fun H (_ : H ∈ (univ : Finset (OrderedTuple h s))) =>
          original_high_short_prefix_influence_le hdeg hmax hn hshort F a hrep hpr
            ⟨fun i => R.val (H.val i), R.property.comp H.property⟩
            ⟨fun i => V.val (H.val i), V.property.comp H.property⟩)
    have hc : (Fintype.card (OrderedTuple h s) : ℝ) ≤ 216 := by
      exact_mod_cast (card_orderedTuple_le_pow h s).trans
        ((Nat.pow_le_pow_left hs h).trans
          ((Nat.pow_le_pow_right (by decide) hshort).trans_eq (by decide : 6^3 = 216)))
    refine (mul_le_mul_of_nonneg_left hb (by norm_num)).trans ?_
    calc
      _ ≤ 256 * (216 * (4147200*((2 : ℝ)^68*ε))) := by gcongr
      _ ≤ _ := by norm_num; linarith only [hε]
  · rw [ite_eq_right hshort]
    have ht : h = 4 := by omega
    subst h
    have hb := sum_le_sum (fun H (_ : H ∈ (univ : Finset (OrderedTuple 4 s))) =>
      original_high_four_prefix_energy_le hdeg hmax hn F a hrep hpr
        ⟨fun i => R.val (H.val i), R.property.comp H.property⟩
        ⟨fun i => V.val (H.val i), V.property.comp H.property⟩)
    simp only [sum_const, card_univ, nsmul_eq_mul, quartic_orderedTuple_card] at hb
    refine (mul_le_mul_of_nonneg_left hb (by norm_num)).trans_eq ?_
    ring

/-- The sum of the parts using at most four prefix coordinates, for either high layer. -/
theorem original_high_low_head_sum_secondMoment_le {d s n : ℕ}
    (hd₁ : 5 ≤ d) (hd₂ : d ≤ 6) (hs : s ≤ 6) (hn : 2^114 < n)
    {C : ℝ} (hC : (2 : ℝ)^8 * (s.descFactorial 4 : ℝ) * (2 : ℝ)^116 ≤ C)
    (F : Equiv.Perm (Fin n) → ℝ) (a : ∀ j, CoefficientArray j n)
    (hrep : IsLayeredNormalizedRepresentation 6 F a)
    {ε : ℝ} (hpr : IsPseudoRandomPerm 6 ε F) (R V : OrderedTuple s n) :
    meanSquare (fun π => ∑ h : Fin 5, coefficientRepresentation (coefficientPrefixPart
      (h := h.val) (k := d-h.val) (a (h.val+(d-h.val))) R V) π) ≤
      5 * (4 * (2 : ℝ)^106 + C) * ε := by
  classical
  have hε : 0 ≤ ε := by
    have hh := original_quintic_sextic_prefix_sum_le hn hs F a hrep hpr R V
    exact nonneg_of_mul_nonneg_right ((meanSquare_nonneg _).trans hh) (by positivity)
  let P (h : Fin 5) := coefficientRepresentation (coefficientPrefixPart
    (h := h.val) (k := d-h.val) (a (h.val+(d-h.val))) R V)
  let B (h : Fin 5) := if h.val ≤ 3 then (2 : ℝ)^106 else C
  have hP (h : Fin 5) : meanSquare (P h) ≤ B h * ε := by
    have he : h.val+(d-h.val) = d := by omega
    refine (original_high_proper_head_secondMoment_le (h := h.val) (t := d-h.val)
      (by omega) (by omega) (by omega) hs hn F a hrep hpr R V).trans ?_
    dsimp only [B]
    split_ifs
    · rfl
    · exact mul_le_mul_of_nonneg_right hC hε
  have hh := meanSquare_sum_le (univ : Finset (Fin 5)) P
  have hm := sum_le_sum (fun h (_ : h ∈ (univ : Finset (Fin 5))) => hP h)
  simp only [card_univ, Fintype.card_fin, Nat.cast_ofNat] at hh
  refine hh.trans ((mul_le_mul_of_nonneg_left hm (by norm_num)).trans_eq ?_)
  norm_num [B, Fin.sum_univ_succ]
  ring

/-- Degree-six pseudo-randomness bounds the analytic influence at every five-pair prefix. -/
theorem permAnalyticInfluence_sextic_five_prefix_le {n : ℕ} (hn : 2^114 < n)
    (F : Equiv.Perm (Fin n) → ℝ) (a : ∀ j, CoefficientArray j n)
    (hrep : IsLayeredNormalizedRepresentation 6 F a)
    {ε : ℝ} (hpr : IsPseudoRandomPerm 6 ε F) (R V : OrderedTuple 5 n) :
    permAnalyticInfluence 6 a R V ≤ (2 : ℝ)^137 * ε := by
  classical
  have hn' : 6 < n := by norm_num at hn; omega
  let X (π : Equiv.Perm (Fin (n-5))) :=
    coefficientRepresentation (a 5) (prefixExtendPermutation R V π) +
    coefficientRepresentation (a 6) (prefixExtendPermutation R V π)
  have hX : meanSquare X ≤ (2 : ℝ)^110 * ε :=
    original_quintic_sextic_prefix_sum_le hn (by decide) F a hrep hpr R V
  have hε : 0 ≤ ε := nonneg_of_mul_nonneg_right ((meanSquare_nonneg X).trans hX) (by positivity)
  let P (d : ℕ) (h : Fin 5) :=
    coefficientRepresentation (coefficientPrefixPart (h := h.val) (k := d-h.val)
      (a (h.val+(d-h.val))) R V)
  let Y₀ := coefficientRepresentation (coefficientPrefixPart (h := 5) (k := 0) (a 5) R V)
  let Y₁ := coefficientRepresentation (coefficientPrefixPart (h := 5) (k := 1) (a 6) R V)
  let W (π : Equiv.Perm (Fin (n-5))) := (∑ h : Fin 5, P 5 h π) + (∑ h : Fin 5, P 6 h π)
  have hz : coefficientRepresentation (coefficientPrefixPart (h := 6) (k := 0) (a 6) R V) = 0 := by
    rw [coefficientPrefixPart_eq_zero_of_lt (by decide : 5 < 6)]
    exact (coefficientRepresentationLinear 0 (n-5)).map_zero
  have hsplit (π : Equiv.Perm (Fin (n-5))) : X π = W π + (Y₀ π + Y₁ π) := by
    have hcast {j k : ℕ} (hj : j = k) (S T : OrderedTuple j n) :
        a k (orderedTupleCast hj S) (orderedTupleCast hj T) = a j S T := by
      subst k
      rfl
    have h5 := coefficientRepresentation_prefix_parts (a 5)
      (isCoordinateSymmetric_of_isNormalizedArray (a 5) (hrep.1 5)) R V π
    have h6 := coefficientRepresentation_prefix_parts (a 6)
      (isCoordinateSymmetric_of_isNormalizedArray (a 6) (hrep.1 6)) R V π
    simp only [hcast] at h5 h6
    rw [Fin.sum_univ_castSucc] at h5
    rw [Fin.sum_univ_castSucc] at h6
    rw [Fin.sum_univ_castSucc (n := 5)] at h6
    change _ = (∑ h : Fin 5, P 5 h π) + Y₀ π at h5
    change _ = (∑ h : Fin 5, P 6 h π) + Y₁ π +
      coefficientRepresentation (coefficientPrefixPart (h := 6) (k := 0) (a 6) R V) π at h6
    rw [hz, Pi.zero_apply, add_zero] at h6
    exact (congrArg₂ (· + ·) h5 h6).trans (add_add_add_comm _ _ _ _)
  have hB (d : ℕ) (hd₁ : 5 ≤ d) (hd₂ : d ≤ 6) :
      meanSquare (fun π => ∑ h : Fin 5, P d h π) ≤
        5 * (4 * (2 : ℝ)^106 + (2 : ℝ)^131) * ε :=
    original_high_low_head_sum_secondMoment_le hd₁ hd₂ (by decide) hn
      (by norm_num [Nat.descFactorial]) F a hrep hpr R V
  have hW : meanSquare W ≤ 20 * (4 * (2 : ℝ)^106 + (2 : ℝ)^131) * ε := by
    refine (meanSquare_add_le _ _).trans
      ((mul_le_mul_of_nonneg_left (add_le_add (hB 5 (by decide) (by decide))
        (hB 6 (by decide) (by decide))) (by norm_num)).trans_eq ?_)
    ring
  have horth : (∑ π, Y₀ π * Y₁ π) = 0 :=
    coefficientRepresentation_mixed_degree_sum_eq_zero (by decide : 0 < 1) _ _
      (isNormalizedArray_full_head_part (h := 5) (t := 1) (a 6) (hrep.1 6) R V)
  have hy (π : Equiv.Perm (Fin (n-5))) : X π - W π = Y₀ π + Y₁ π := by rw [hsplit]; ring
  have hsum := meanSquare_sub_le X W
  simp_rw [hy, meanSquare_add_of_orthogonal Y₀ Y₁ horth] at hsum
  have h0 : permAnalyticInfluenceLayer (by decide : 5 ≤ 5) (a 5) R V ≤ meanSquare Y₀ := by
    simpa [meanSquare, avg, Y₀] using
      permAnalyticInfluenceLayer_le_full_head_mean (t := 0) (by omega) (by omega) (a 5) (hrep.1 5) R V
  have h1 : permAnalyticInfluenceLayer (by decide : 5 ≤ 6) (a 6) R V ≤ meanSquare Y₁ := by
    simpa [meanSquare, avg, Y₁] using
      permAnalyticInfluenceLayer_le_full_head_mean (t := 1) (by omega) (by omega) (a 6) (hrep.1 6) R V
  have heq : permAnalyticInfluence 6 a R V =
      permAnalyticInfluenceLayer (by decide : 5 ≤ 5) (a 5) R V +
      permAnalyticInfluenceLayer (by decide : 5 ≤ 6) (a 6) R V := by
    simp [permAnalyticInfluence, sum_range_succ]
  rw [heq]
  refine (add_le_add h0 h1).trans (hsum.trans
    ((mul_le_mul_of_nonneg_left (add_le_add hX hW) (by norm_num)).trans ?_))
  norm_num
  linarith only [hε]

end Slice.SymmetricGroup
