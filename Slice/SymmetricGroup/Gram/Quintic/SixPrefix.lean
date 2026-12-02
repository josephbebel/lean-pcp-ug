import Probability.Average.L2Triangle
import Probability.Average.Lemmas
import Slice.SymmetricGroup.Gram.Quintic.FivePrefix

/-!
# Degree-six analytic influences at six pairs

The full-head part of the sextic layer is constant. Taking means discards the normalized
linear part with five heads; its constant component is controlled by the missing-tail
factor in the restriction estimate.
-/

open Finset Probability
open scoped BigOperators

noncomputable section

namespace Slice.SymmetricGroup

open AnalyticContraction

/-- The square of the top-order coefficient is the layer influence divided by the factorial
squared, when the entire tuple is fixed. -/
theorem coefficient_sq_eq_top_influence {h n : ℕ} (hn : 0 < n)
    (a : CoefficientArray h n) (R V : OrderedTuple h n) :
    (a R V)^2 = (1 / (Nat.factorial h : ℝ)^2) *
      permAnalyticInfluenceLayer (le_refl h) a R V := by
  classical
  have hh := raw_coefficient_prefix_square_sum (h := h) (k := 0) hn a R V
  have happ (u : Fin h → Fin n) (v : Fin 0 → Fin n) : Fin.append u v = u := by
    rw [Fin.append_right_nil _ _ rfl]
    rfl
  let : Unique (Fin 0 → Fin n) := ⟨⟨Fin.elim0⟩, fun _ => Subsingleton.elim _ _⟩
  simp only [happ, Fintype.sum_unique, pow_zero, rawCoefficient,
    dite_eq_left R.property, dite_eq_left V.property] at hh
  exact hh

/-- The constant fixed-head part is a sum over injective placements of the head. -/
theorem coefficientPrefixPart_degreeZero_apply {h s n : ℕ} (a : CoefficientArray h n)
    (R V : OrderedTuple s n) (π : Equiv.Perm (Fin (n-s))) :
    coefficientRepresentation (coefficientPrefixPart (h := h) (k := 0) a R V) π =
      ∑ H : OrderedTuple h s, a ⟨fun i => R.val (H.val i), R.property.comp H.property⟩
        ⟨fun i => V.val (H.val i), V.property.comp H.property⟩ := by
  classical
  rw [coefficientPrefixPart_representation]
  have happ (u : Fin h → Fin n) (v : Fin 0 → Fin n) : Fin.append u v = u := by
    rw [Fin.append_right_nil _ _ rfl]
    rfl
  have hc : (h + 0).choose h = 1 := Nat.choose_self h
  simp only [happ, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero,
    one_nsmul, hc, Nat.cast_one, one_mul]
  let f (I : Fin h → Fin s) := rawCoefficient a (fun i => R.val (I i)) (fun i => V.val (I i))
  change ∑ I, f I = _
  have hf (H : OrderedTuple h s) : f H.val = a
      ⟨fun i => R.val (H.val i), R.property.comp H.property⟩
      ⟨fun i => V.val (H.val i), V.property.comp H.property⟩ := by
    have hR : Function.Injective (fun i => R.val (H.val i)) := R.property.comp H.property
    have hV : Function.Injective (fun i => V.val (H.val i)) := V.property.comp H.property
    simp only [f, rawCoefficient, dite_eq_left hR, dite_eq_left hV]
  simp_rw [← hf]
  change ∑ I, f I = ∑ H : {I : Fin h → Fin s // Function.Injective I}, f H.val
  rw [← sum_subtype (s := (univ : Finset (Fin h → Fin s)).filter Function.Injective)
    (by simp) f, sum_filter]
  apply sum_congr rfl
  intro I _
  by_cases hI : Function.Injective I
  · rw [ite_eq_left hI]
  · have hbad : ¬ Function.Injective (fun i => R.val (I i)) :=
      fun hh => hI fun _ _ hij => hh (congrArg R.val hij)
    simp only [ite_eq_right hI, f, rawCoefficient, dite_eq_right hbad]

/-- The mean square of a function bounds the square of its mean. -/
theorem finite_avg_sq_le_meanSquare {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    (avg f)^2 ≤ meanSquare f := by
  simpa [avg_const, meanSquare] using avg_mul_sq_le_avg_sq_mul_avg_sq f (fun _ => 1)

/-- The quintic all-head part on a six-pair fiber is bounded by the five-pair influences. -/
theorem original_quintic_five_head_mean_sq_le {n : ℕ} (hn : 2^114 < n)
    (F : Equiv.Perm (Fin n) → ℝ) (a : ∀ j, CoefficientArray j n)
    (hrep : IsLayeredNormalizedRepresentation 6 F a)
    {ε : ℝ} (hpr : IsPseudoRandomPerm 6 ε F) (R V : OrderedTuple 6 n) :
    (avg (coefficientRepresentation (coefficientPrefixPart (h := 5) (k := 0)
      (a 5) R V)))^2 ≤ 36 * (2 : ℝ)^137 * ε := by
  classical
  have hn' : 0 < n := by norm_num at hn; omega
  let g (H : OrderedTuple 5 6) := a 5 ⟨fun i => R.val (H.val i), R.property.comp H.property⟩
    ⟨fun i => V.val (H.val i), V.property.comp H.property⟩
  have h (H : OrderedTuple 5 6) : (g H)^2 ≤ ((2 : ℝ)^137 / 14400) * ε := by
    let S : OrderedTuple 5 n := ⟨fun i => R.val (H.val i), R.property.comp H.property⟩
    let T : OrderedTuple 5 n := ⟨fun i => V.val (H.val i), V.property.comp H.property⟩
    have hsum := permAnalyticInfluence_sextic_five_prefix_le hn F a hrep hpr S T
    have h6 := permAnalyticInfluenceLayer_nonneg (by decide : 5 ≤ 6) (a 6) S T
    have heq : permAnalyticInfluence 6 a S T =
        permAnalyticInfluenceLayer (le_refl 5) (a 5) S T +
        permAnalyticInfluenceLayer (by decide : 5 ≤ 6) (a 6) S T := by
      simp [permAnalyticInfluence, sum_range_succ]
    rw [heq] at hsum
    change (a 5 S T)^2 ≤ _
    rw [coefficient_sq_eq_top_influence hn' (a 5) S T]
    norm_num [Nat.factorial]
    linarith only [hsum, h6]
  have hc : Fintype.card (OrderedTuple 5 6) = 720 := by
    rw [quartic_orderedTuple_card]
    decide
  have hcauchy := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (OrderedTuple 5 6))) (f := g)
  have hsum := sum_le_sum (fun H (_ : H ∈ (univ : Finset (OrderedTuple 5 6))) => h H)
  simp only [sum_const, card_univ, nsmul_eq_mul, hc, Nat.cast_ofNat] at hsum hcauchy
  change (avg (fun π => coefficientRepresentation (coefficientPrefixPart
    (h := 5) (k := 0) (a 5) R V) π))^2 ≤ _
  simp_rw [coefficientPrefixPart_degreeZero_apply]
  change (avg (fun _ : Equiv.Perm (Fin (n-6)) => ∑ H, g H))^2 ≤ _
  rw [avg_const]
  linarith only [hcauchy, hsum]

/-- The five-head sextic contribution to the mean is small, even when its linear part has
large second moment. -/
theorem original_sextic_five_head_mean_sq_le {n : ℕ} (hn : 2^114 < n)
    (F : Equiv.Perm (Fin n) → ℝ) (a : ∀ j, CoefficientArray j n)
    (hrep : IsLayeredNormalizedRepresentation 6 F a)
    {ε : ℝ} (hpr : IsPseudoRandomPerm 6 ε F) (R V : OrderedTuple 6 n) :
    (avg (coefficientRepresentation (coefficientPrefixPart (h := 5) (k := 1)
      (a 6) R V)))^2 ≤ (2 : ℝ)^115 * ε := by
  classical
  have hm : 2^113 ≤ n-6 := by norm_num at hn ⊢; omega
  have hlarge : 2 ≤ n-6 := by norm_num at hm; omega
  have hbalance : n ≤ 2*(n-6) := by norm_num at hm; omega
  let L := coefficientRepresentation (coefficientPrefixPart (h := 5) (k := 1) (a 6) R V)
  obtain ⟨b, hb⟩ := exists_isLayeredNormalizedRepresentation 1 L
    (coefficientRepresentation_mem_permDegreeLE _)
  have hL : L = fun π => coefficientRepresentation (b 0) π + coefficientRepresentation (b 1) π := by
    funext π
    simpa [sum_range_succ] using congrFun hb.2 π
  have hmean1 : avg (coefficientRepresentation (b 1)) = 0 := by
    let u : CoefficientArray 0 (n-6) := fun _ _ => 1
    have hu (π : Equiv.Perm (Fin (n-6))) : coefficientRepresentation u π = 1 := by
      let : Unique (OrderedTuple 0 (n-6)) :=
        ⟨⟨⟨Fin.elim0, fun i => Fin.elim0 i⟩⟩, fun S => Subtype.ext (Subsingleton.elim _ _)⟩
      simp [coefficientRepresentation, permMonomial, u]
    have hh := coefficientRepresentation_mixed_degree_sum_eq_zero (by decide : 0 < 1) u (b 1) (hb.1 1)
    simp_rw [hu, one_mul] at hh
    simp [avg, hh]
  have hmeanL : avg L = avg (coefficientRepresentation (b 0)) := by
    rw [hL, avg_add, hmean1, add_zero]
  rw [show _ = (avg L)^2 from rfl, hmeanL]
  have hbnd := coefficientPrefixPart_layer_le (h := 5) (j := 0) (r := 1) (by decide)
    hlarge hbalance (a 6) (hrep.1 6) R V b hb
  let I (H : OrderedTuple 5 6) := permAnalyticInfluenceLayer (by decide : 5 ≤ 6) (a 6)
    ⟨fun i => R.val (H.val i), R.property.comp H.property⟩
    ⟨fun i => V.val (H.val i), V.property.comp H.property⟩
  have hsum : (∑ H, I H) ≤ 720 * ((2 : ℝ)^137 * ε) := by
    have h (H : OrderedTuple 5 6) : I H ≤ (2 : ℝ)^137 * ε := by
      let S : OrderedTuple 5 n := ⟨fun i => R.val (H.val i), R.property.comp H.property⟩
      let T : OrderedTuple 5 n := ⟨fun i => V.val (H.val i), V.property.comp H.property⟩
      exact (permAnalyticInfluenceLayer_le_permAnalyticInfluence 6 (by decide : 5 ≤ 6)
        (by decide : 6 ≤ 6) a S T).trans
        (permAnalyticInfluence_sextic_five_prefix_le hn F a hrep hpr S T)
    have hh := sum_le_sum (fun H (_ : H ∈ (univ : Finset (OrderedTuple 5 6))) => h H)
    simpa only [sum_const, card_univ, nsmul_eq_mul, quartic_orderedTuple_card,
      show (6 : ℕ).descFactorial 5 = 720 by decide, Nat.cast_ofNat] using hh
  have hI : 0 ≤ ∑ H, I H := sum_nonneg fun H _ => permAnalyticInfluenceLayer_nonneg _ _ _ _
  let C : ℝ := 8 * 6^2 * 6^7 / (720^2 * ((n-6 : ℕ) : ℝ))
  have hsecond : meanSquare (coefficientRepresentation (b 0)) ≤ C * ∑ H, I H := by
    norm_num [meanSquare, avg, C, I, Nat.factorial, Nat.choose] at hbnd ⊢
    exact hbnd
  have hC : C ≤ 1 / (2 : ℝ)^32 := by
    let m : ℝ := (n-6 : ℕ)
    have hmR : (2 : ℝ)^113 ≤ m := by
      dsimp only [m]
      exact_mod_cast hm
    have hp : 0 < m := lt_of_lt_of_le (by positivity) hmR
    change 8 * 6^2 * 6^7 / (720^2 * m) ≤ 1 / (2 : ℝ)^32
    rw [div_le_iff₀ (by positivity)]
    norm_num at hmR ⊢
    linarith only [hmR]
  have hε : 0 ≤ ε := by
    have he := hI.trans hsum
    rw [← mul_assoc] at he
    exact nonneg_of_mul_nonneg_right he (by positivity)
  refine (finite_avg_sq_le_meanSquare _).trans (hsecond.trans
    ((mul_le_mul_of_nonneg_right hC hI).trans
      ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_)))
  norm_num
  linarith only [hε]

/-- Degree-six pseudo-randomness bounds the analytic influence at every six-pair prefix. -/
theorem permAnalyticInfluence_sextic_six_prefix_le {n : ℕ} (hn : 2^114 < n)
    (F : Equiv.Perm (Fin n) → ℝ) (a : ∀ j, CoefficientArray j n)
    (hrep : IsLayeredNormalizedRepresentation 6 F a)
    {ε : ℝ} (hpr : IsPseudoRandomPerm 6 ε F) (R V : OrderedTuple 6 n) :
    permAnalyticInfluence 6 a R V ≤ (2 : ℝ)^144 * ε := by
  classical
  have hn' : 6 < n := by norm_num at hn; omega
  let X (π : Equiv.Perm (Fin (n-6))) :=
    coefficientRepresentation (a 5) (prefixExtendPermutation R V π) +
    coefficientRepresentation (a 6) (prefixExtendPermutation R V π)
  have hX : meanSquare X ≤ (2 : ℝ)^110 * ε :=
    original_quintic_sextic_prefix_sum_le hn (by decide) F a hrep hpr R V
  have hε : 0 ≤ ε := nonneg_of_mul_nonneg_right ((meanSquare_nonneg X).trans hX) (by positivity)
  let P (d : ℕ) (h : Fin 5) :=
    coefficientRepresentation (coefficientPrefixPart (h := h.val) (k := d-h.val)
      (a (h.val+(d-h.val))) R V)
  let W (π : Equiv.Perm (Fin (n-6))) := (∑ h : Fin 5, P 5 h π) + (∑ h : Fin 5, P 6 h π)
  let L₀ := coefficientRepresentation (coefficientPrefixPart (h := 5) (k := 0) (a 5) R V)
  let L₁ := coefficientRepresentation (coefficientPrefixPart (h := 5) (k := 1) (a 6) R V)
  let Y := coefficientRepresentation (coefficientPrefixPart (h := 6) (k := 0) (a 6) R V)
  have hsplit (π : Equiv.Perm (Fin (n-6))) : X π = W π + (L₀ π + L₁ π) + Y π := by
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
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (n := 5)] at h6
    change _ = (∑ h : Fin 5, P 5 h π) + L₀ π at h5
    change _ = (∑ h : Fin 5, P 6 h π) + L₁ π + Y π at h6
    exact (congrArg₂ (· + ·) h5 h6).trans
      ((add_assoc _ _ _).symm.trans (congrArg (· + Y π) (add_add_add_comm _ _ _ _)))
  have hB (d : ℕ) (hd₁ : 5 ≤ d) (hd₂ : d ≤ 6) :
      meanSquare (fun π => ∑ h : Fin 5, P d h π) ≤
        5 * (4 * (2 : ℝ)^106 + (2 : ℝ)^133) * ε :=
    original_high_low_head_sum_secondMoment_le hd₁ hd₂ (by decide) hn
      (by norm_num [Nat.descFactorial]) F a hrep hpr R V
  have hW : meanSquare W ≤ 20 * (4 * (2 : ℝ)^106 + (2 : ℝ)^133) * ε := by
    refine (meanSquare_add_le _ _).trans
      ((mul_le_mul_of_nonneg_left (add_le_add (hB 5 (by decide) (by decide))
        (hB 6 (by decide) (by decide))) (by norm_num)).trans_eq ?_)
    ring
  let D (π : Equiv.Perm (Fin (n-6))) := X π - W π
  have hD : (avg D)^2 ≤ (2 : ℝ)^139 * ε := by
    refine (finite_avg_sq_le_meanSquare D).trans ((meanSquare_sub_le X W).trans
      ((mul_le_mul_of_nonneg_left (add_le_add hX hW) (by norm_num)).trans ?_))
    norm_num
    linarith only [hε]
  have hL₀ : (avg L₀)^2 ≤ 36 * (2 : ℝ)^137 * ε :=
    original_quintic_five_head_mean_sq_le hn F a hrep hpr R V
  have hL₁ : (avg L₁)^2 ≤ (2 : ℝ)^115 * ε :=
    original_sextic_five_head_mean_sq_le hn F a hrep hpr R V
  have hy (π : Equiv.Perm (Fin (n-6))) : Y π = D π - L₀ π - L₁ π := by
    dsimp only [D]
    rw [hsplit]
    ring
  have hmean : avg Y = avg D - avg L₀ - avg L₁ := by
    rw [avg_eq_of_const hy, avg_sub, avg_sub]
  have hconst : meanSquare Y = (avg Y)^2 := by
    change avg (fun π => Y π ^ 2) = (avg (fun π => Y π))^2
    simp only [Y, coefficientPrefixPart_degreeZero_apply, avg_const]
  have hybound : (avg Y)^2 ≤ (2 : ℝ)^144 * ε := by
    rw [hmean]
    calc
      _ ≤ 3 * ((avg D)^2 + (avg L₀)^2 + (avg L₁)^2) := by
        nlinarith only [sq_nonneg (avg D + avg L₀), sq_nonneg (avg D + avg L₁),
          sq_nonneg (avg L₀ - avg L₁)]
      _ ≤ _ := by
        norm_num at hD hL₀ hL₁ ⊢
        linarith only [hD, hL₀, hL₁, hε]
  have hi : permAnalyticInfluenceLayer (by decide : 6 ≤ 6) (a 6) R V ≤ meanSquare Y := by
    simpa [meanSquare, avg, Y] using
      permAnalyticInfluenceLayer_le_full_head_mean (t := 0) (by omega) (by omega) (a 6) (hrep.1 6) R V
  have heq : permAnalyticInfluence 6 a R V =
      permAnalyticInfluenceLayer (by decide : 6 ≤ 6) (a 6) R V := by
    simp [permAnalyticInfluence, sum_range_succ]
  rw [heq]
  exact hi.trans (hconst.trans_le hybound)

end Slice.SymmetricGroup
