import Probability.Average.L2Triangle

/-!
# Interpolation of finite moments

Two applications of Cauchy–Schwarz bound the second moment by the first and
fourth moments. The scalar consequence separates the contribution of an
additive error in a fourth-moment estimate.
-/

namespace Probability

/-- Finite `(2,4)` interpolation for a nonnegative function.  This is the root-free form of the
`(3/2,3)` Holder step used on the conditioned influence function. -/
theorem avg_sq_pow_three_le_avg_one_sq_mul_avg_four
    {α : Type*} [Fintype α] [Nonempty α] (G : α → ℝ) (hG : ∀ x, 0 ≤ G x) :
    (Probability.avg (fun x => G x ^ 2)) ^ 3 ≤
      (Probability.avg G) ^ 2 * Probability.avg (fun x => G x ^ 4) := by
  let A : ℝ := Probability.avg G
  let B : ℝ := Probability.avg (fun x => G x ^ 2)
  let C : ℝ := Probability.avg (fun x => G x ^ 3)
  let D : ℝ := Probability.avg (fun x => G x ^ 4)
  have hA : 0 ≤ A := by
    dsimp [A]
    exact Probability.avg_nonneg hG
  have hB : 0 ≤ B := by
    dsimp [B]
    exact Probability.avg_nonneg (fun x => sq_nonneg (G x))
  have hC : 0 ≤ C := by
    dsimp [C]
    exact Probability.avg_nonneg (fun x => by have := hG x; positivity)
  have hD : 0 ≤ D := by
    dsimp [D]
    exact Probability.avg_nonneg (fun x => by have := hG x; positivity)
  have h1raw := Probability.avg_mul_sq_le_avg_sq_mul_avg_sq
    (fun x => Real.sqrt (G x)) (fun x => G x * Real.sqrt (G x))
  have h1 : B ^ 2 ≤ A * C := by
    calc
      B ^ 2 = (Probability.avg (fun x => Real.sqrt (G x) *
          (G x * Real.sqrt (G x)))) ^ 2 := by
            congr 1
            apply congrArg Probability.avg
            funext x
            have hs : (Real.sqrt (G x)) ^ 2 = G x := Real.sq_sqrt (hG x)
            nlinarith
      _ ≤ Probability.avg (fun x => (Real.sqrt (G x)) ^ 2) *
          Probability.avg (fun x => (G x * Real.sqrt (G x)) ^ 2) := h1raw
      _ = A * C := by
        congr 1
        · apply congrArg Probability.avg
          funext x
          exact Real.sq_sqrt (hG x)
        · apply congrArg Probability.avg
          funext x
          have hs : (Real.sqrt (G x)) ^ 2 = G x := Real.sq_sqrt (hG x)
          calc
            (G x * Real.sqrt (G x)) ^ 2 = G x ^ 2 * (Real.sqrt (G x)) ^ 2 := by ring
            _ = G x ^ 3 := by rw [hs]; ring
  have h2raw := Probability.avg_mul_sq_le_avg_sq_mul_avg_sq G (fun x => G x ^ 2)
  have h2 : C ^ 2 ≤ B * D := by
    calc
      C ^ 2 = (Probability.avg (fun x => G x * G x ^ 2)) ^ 2 := by
        congr 1
        apply congrArg Probability.avg
        funext x
        ring
      _ ≤ Probability.avg (fun x => G x ^ 2) * Probability.avg (fun x => (G x ^ 2) ^ 2) := h2raw
      _ = B * D := by
        congr 1
        apply congrArg Probability.avg
        funext x
        ring
  change B ^ 3 ≤ A ^ 2 * D
  by_cases hBzero : B = 0
  · rw [hBzero]
    simpa using mul_nonneg (sq_nonneg A) hD
  · have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hBzero)
    have h1sq : B ^ 2 * B ^ 2 ≤ (A * C) * (A * C) := by
      exact mul_le_mul h1 h1 (by positivity) (by positivity)
    have h2scaled : A ^ 2 * C ^ 2 ≤ A ^ 2 * (B * D) := by
      simpa [pow_two] using mul_le_mul_of_nonneg_left h2 (sq_nonneg A)
    have hcombined : B ^ 4 ≤ A ^ 2 * (B * D) := by
      calc
        B ^ 4 = B ^ 2 * B ^ 2 := by ring
        _ ≤ (A * C) * (A * C) := h1sq
        _ = A ^ 2 * C ^ 2 := by ring
        _ ≤ A ^ 2 * (B * D) := h2scaled
    apply le_of_mul_le_mul_right _ hBpos
    calc
      B ^ 3 * B = B ^ 4 := by ring
      _ ≤ A ^ 2 * (B * D) := hcombined
      _ = A ^ 2 * D * B := by ring

/-- If a fourth moment is bounded by a square with an additive error, interpolation separates the
main influence term from the squared error.  This is the scalar split used immediately after the
conditioned hypercontractive estimate in Lemma 4.9. -/
theorem fourthMoment_le_of_interpolation
    {A B D e c H : ℝ} (hB : 0 ≤ B) (he : 0 ≤ e) (hc : 0 ≤ c) (hH : 0 ≤ H)
    (hholder : B ^ 3 ≤ A ^ 2 * D)
    (hD : D ≤ H * (c * B + e) ^ 2) :
    D ≤ 64 * H ^ 3 * c ^ 6 * A ^ 4 + 4 * H * e ^ 2 := by
  by_cases hcase : c * B ≤ e
  · have hs : c * B + e ≤ 2 * e := by nlinarith
    have hs2 : (c * B + e) ^ 2 ≤ (2 * e) ^ 2 := by
      exact (sq_le_sq₀ (by nlinarith) (by nlinarith)).2 hs
    have hmain : D ≤ 4 * H * e ^ 2 := by
      calc
        D ≤ H * (c * B + e) ^ 2 := hD
        _ ≤ H * (2 * e) ^ 2 := mul_le_mul_of_nonneg_left hs2 hH
        _ = 4 * H * e ^ 2 := by ring
    have hmainnonneg : 0 ≤ 64 * H ^ 3 * c ^ 6 * A ^ 4 := by positivity
    linarith
  · have hcase' : e < c * B := lt_of_not_ge hcase
    have hcB : 0 < c * B := lt_of_le_of_lt he hcase'
    have hcpos : 0 < c := by
      by_contra h
      have : c ≤ 0 := le_of_not_gt h
      nlinarith
    have hBpos : 0 < B := by
      by_contra h
      have : B ≤ 0 := le_of_not_gt h
      nlinarith
    have hsum : c * B + e ≤ 2 * c * B := by nlinarith
    have hsquare : (c * B + e) ^ 2 ≤ (2 * c * B) ^ 2 := by
      exact (sq_le_sq₀ (by nlinarith) (by nlinarith)).2 hsum
    have hDsmall : D ≤ 4 * H * c ^ 2 * B ^ 2 := by
      calc
        D ≤ H * (2 * c * B) ^ 2 :=
          le_trans hD (mul_le_mul_of_nonneg_left hsquare hH)
        _ = 4 * H * c ^ 2 * B ^ 2 := by ring
    have hholder' : B ^ 3 ≤ 4 * H * c ^ 2 * A ^ 2 * B ^ 2 := by
      calc
        B ^ 3 ≤ A ^ 2 * D := hholder
        _ ≤ A ^ 2 * (4 * H * c ^ 2 * B ^ 2) :=
          mul_le_mul_of_nonneg_left hDsmall (sq_nonneg A)
        _ = 4 * H * c ^ 2 * A ^ 2 * B ^ 2 := by ring
    have hBbound : B ≤ 4 * H * c ^ 2 * A ^ 2 := by
      apply le_of_mul_le_mul_right _ (sq_pos_of_pos hBpos)
      calc
        B * B ^ 2 = B ^ 3 := by ring
        _ ≤ 4 * H * c ^ 2 * A ^ 2 * B ^ 2 := hholder'
        _ = (4 * H * c ^ 2 * A ^ 2) * B ^ 2 := by ring
    have hBsq : B ^ 2 ≤ (4 * H * c ^ 2 * A ^ 2) ^ 2 := by
      exact (sq_le_sq₀ hB (by positivity)).2 hBbound
    have hD' : D ≤ 64 * H ^ 3 * c ^ 6 * A ^ 4 := by
      calc
        D ≤ 4 * H * c ^ 2 * B ^ 2 := hDsmall
        _ ≤ 4 * H * c ^ 2 * (4 * H * c ^ 2 * A ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_left hBsq (by positivity)
        _ = 64 * H ^ 3 * c ^ 6 * A ^ 4 := by ring
    nlinarith [hD']

/-- When the first moment is bounded by the sum of two nonnegative terms, the scalar split
separates the two fourth powers and the error. -/
theorem fourthMoment_le_of_interpolation_add
    {A B D u v c₁ c₂ H e : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hc₂ : 0 ≤ c₂) (hH : 0 ≤ H) (he : 0 ≤ e)
    (hmean : A ≤ c₁ * (u + v)) (hinterp : B ^ 3 ≤ A ^ 2 * D)
    (hD : D ≤ H * (c₂ * B + e) ^ 2) :
    D ≤ (512 * H ^ 3 * c₂ ^ 6 * c₁ ^ 4) * (u ^ 4 + v ^ 4) + 4 * H * e ^ 2 := by
  have hsum : (u + v) ^ 4 ≤ 8 * (u ^ 4 + v ^ 4) := by
    simpa only [show (2 : ℝ) ^ (4 - 1 : ℕ) = 8 by norm_num] using add_pow_le hu hv 4
  have hpow : A ^ 4 ≤ c₁ ^ 4 * (8 * (u ^ 4 + v ^ 4)) := by
    calc
      A ^ 4 ≤ (c₁ * (u + v)) ^ 4 := pow_le_pow_left₀ hA hmean 4
      _ = c₁ ^ 4 * (u + v) ^ 4 := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)
  have hfactor : 0 ≤ 64 * H ^ 3 * c₂ ^ 6 := by positivity
  have hmain := mul_le_mul_of_nonneg_left hpow hfactor
  calc
    D ≤ 64 * H ^ 3 * c₂ ^ 6 * A ^ 4 + 4 * H * e ^ 2 :=
      fourthMoment_le_of_interpolation hB he hc₂ hH hinterp hD
    _ ≤ 64 * H ^ 3 * c₂ ^ 6 * (c₁ ^ 4 * (8 * (u ^ 4 + v ^ 4))) + 4 * H * e ^ 2 :=
      add_le_add hmain (le_refl (4 * H * e ^ 2))
    _ = _ := by ring

end Probability
