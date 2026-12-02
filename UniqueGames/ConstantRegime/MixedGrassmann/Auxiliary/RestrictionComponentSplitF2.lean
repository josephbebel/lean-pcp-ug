import UniqueGames.ConstantRegime.MixedGrassmann.Auxiliary.HonestCompleteness

/-!
# Inter/fiber split for auxiliary common-restriction games

This module decomposes each side's common-restriction consistency value into the full-atlas
inter-patch and same-image fiber contributions. The values use common-restriction local tests;
the decomposition concerns these tests rather than the complete-label consistency games.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

local instance instFactNatPrimeTwo_auxiliaryCommonRestrictionComponentSplit :
    Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_auxiliaryCommonRestrictionComponentSplit : NeZero 2 :=
  ⟨by decide⟩

namespace AffineProjectionQuotientEdge

variable {D r R : ℕ} {G : AffineProjectionOuter 2 D}

/-- Left inter-patch part of the repaired common-restriction value. -/
def auxiliaryLeftCommonInterRestrictionValue
    [Fintype (G.U × FullAtlasInterPair G.a r)]
    (interWeight : G.U × FullAtlasInterPair G.a r → NNReal)
    (ρ : ℝ)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) : ℝ :=
  ∑ e : G.U × FullAtlasInterPair G.a r,
    (interWeight e : ℝ) *
      auxiliaryLeftCommonRestrictionLocalValue
        (AuxiliaryLeftConsistencyBaseEdge.inter e) ρ ℓ

/-- Left same-image fiber part of the repaired common-restriction value. -/
def auxiliaryLeftCommonFiberRestrictionValue
    [Fintype (G.U × FullAtlasFiberPair G.a r)]
    (fiberWeight : G.U × FullAtlasFiberPair G.a r → NNReal)
    (ρ : ℝ)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) : ℝ :=
  ∑ e : G.U × FullAtlasFiberPair G.a r,
    (fiberWeight e : ℝ) *
      auxiliaryLeftCommonRestrictionLocalValue
        (AuxiliaryLeftConsistencyBaseEdge.fiber e) ρ ℓ

/-- Right inter-patch part of the repaired common-restriction value. -/
def auxiliaryRightCommonInterRestrictionValue
    [Fintype (G.V × FullAtlasInterPair G.b r)]
    (interWeight : G.V × FullAtlasInterPair G.b r → NNReal)
    (ρ : ℝ)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) : ℝ :=
  ∑ e : G.V × FullAtlasInterPair G.b r,
    (interWeight e : ℝ) *
      auxiliaryRightCommonRestrictionLocalValue
        (AuxiliaryRightConsistencyBaseEdge.inter e) ρ ℓ

/-- Right same-image fiber part of the repaired common-restriction value. -/
def auxiliaryRightCommonFiberRestrictionValue
    [Fintype (G.V × FullAtlasFiberPair G.b r)]
    (fiberWeight : G.V × FullAtlasFiberPair G.b r → NNReal)
    (ρ : ℝ)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) : ℝ :=
  ∑ e : G.V × FullAtlasFiberPair G.b r,
    (fiberWeight e : ℝ) *
      auxiliaryRightCommonRestrictionLocalValue
        (AuxiliaryRightConsistencyBaseEdge.fiber e) ρ ℓ

/-- The repaired left aggregate splits exactly according to the inter/fiber base mixture. -/
theorem auxiliaryLeftCommonRestrictionValue_eq_inter_fiber_mix
    [Fintype (G.U × FullAtlasInterPair G.a r)]
    [Fintype (G.U × FullAtlasFiberPair G.a r)]
    (αLi αLf : NNReal)
    (interWeight : G.U × FullAtlasInterPair G.a r → NNReal)
    (fiberWeight : G.U × FullAtlasFiberPair G.a r → NNReal)
    (ρ : ℝ)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) :
    auxiliaryLeftCommonRestrictionValue
        (auxiliaryLeftConsistencyBaseWeight (G := G) (r := r)
          αLi αLf interWeight fiberWeight) ρ ℓ =
      (αLi : ℝ) * auxiliaryLeftCommonInterRestrictionValue interWeight ρ ℓ +
        (αLf : ℝ) * auxiliaryLeftCommonFiberRestrictionValue fiberWeight ρ ℓ := by
  classical
  unfold auxiliaryLeftCommonRestrictionValue
  have hsum_equiv :
      (∑ e : AuxiliaryLeftConsistencyBaseEdge G r,
          (auxiliaryLeftConsistencyBaseWeight (G := G) (r := r)
            αLi αLf interWeight fiberWeight e : ℝ) *
            auxiliaryLeftCommonRestrictionLocalValue e ρ ℓ) =
        ∑ e :
            Sum
              (G.U × FullAtlasInterPair G.a r)
              (G.U × FullAtlasFiberPair G.a r),
          match e with
          | Sum.inl e =>
              (αLi : ℝ) * (interWeight e : ℝ) *
                auxiliaryLeftCommonRestrictionLocalValue
                  (AuxiliaryLeftConsistencyBaseEdge.inter e) ρ ℓ
          | Sum.inr e =>
              (αLf : ℝ) * (fiberWeight e : ℝ) *
                auxiliaryLeftCommonRestrictionLocalValue
                  (AuxiliaryLeftConsistencyBaseEdge.fiber e) ρ ℓ := by
    exact Fintype.sum_equiv
      (AuxiliaryLeftConsistencyBaseEdge.equivSum (G := G) (r := r))
      (fun e : AuxiliaryLeftConsistencyBaseEdge G r =>
        (auxiliaryLeftConsistencyBaseWeight (G := G) (r := r)
          αLi αLf interWeight fiberWeight e : ℝ) *
          auxiliaryLeftCommonRestrictionLocalValue e ρ ℓ)
      (fun e :
          Sum
            (G.U × FullAtlasInterPair G.a r)
            (G.U × FullAtlasFiberPair G.a r) =>
        match e with
        | Sum.inl e =>
            (αLi : ℝ) * (interWeight e : ℝ) *
              auxiliaryLeftCommonRestrictionLocalValue
                (AuxiliaryLeftConsistencyBaseEdge.inter e) ρ ℓ
        | Sum.inr e =>
            (αLf : ℝ) * (fiberWeight e : ℝ) *
              auxiliaryLeftCommonRestrictionLocalValue
                (AuxiliaryLeftConsistencyBaseEdge.fiber e) ρ ℓ)
      (by intro e; cases e <;> rfl)
  rw [hsum_equiv]
  simp only [Fintype.sum_sum_type]
  unfold auxiliaryLeftCommonInterRestrictionValue
    auxiliaryLeftCommonFiberRestrictionValue
  rw [Finset.mul_sum, Finset.mul_sum]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro e _he
    ring
  · apply Finset.sum_congr rfl
    intro e _he
    ring

/-- The repaired right aggregate splits exactly according to the inter/fiber base mixture. -/
theorem auxiliaryRightCommonRestrictionValue_eq_inter_fiber_mix
    [Fintype (G.V × FullAtlasInterPair G.b r)]
    [Fintype (G.V × FullAtlasFiberPair G.b r)]
    (αRi αRf : NNReal)
    (interWeight : G.V × FullAtlasInterPair G.b r → NNReal)
    (fiberWeight : G.V × FullAtlasFiberPair G.b r → NNReal)
    (ρ : ℝ)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) :
    auxiliaryRightCommonRestrictionValue
        (auxiliaryRightConsistencyBaseWeight (G := G) (r := r)
          αRi αRf interWeight fiberWeight) ρ ℓ =
      (αRi : ℝ) * auxiliaryRightCommonInterRestrictionValue interWeight ρ ℓ +
        (αRf : ℝ) * auxiliaryRightCommonFiberRestrictionValue fiberWeight ρ ℓ := by
  classical
  unfold auxiliaryRightCommonRestrictionValue
  have hsum_equiv :
      (∑ e : AuxiliaryRightConsistencyBaseEdge G r,
          (auxiliaryRightConsistencyBaseWeight (G := G) (r := r)
            αRi αRf interWeight fiberWeight e : ℝ) *
            auxiliaryRightCommonRestrictionLocalValue e ρ ℓ) =
        ∑ e :
            Sum
              (G.V × FullAtlasInterPair G.b r)
              (G.V × FullAtlasFiberPair G.b r),
          match e with
          | Sum.inl e =>
              (αRi : ℝ) * (interWeight e : ℝ) *
                auxiliaryRightCommonRestrictionLocalValue
                  (AuxiliaryRightConsistencyBaseEdge.inter e) ρ ℓ
          | Sum.inr e =>
              (αRf : ℝ) * (fiberWeight e : ℝ) *
                auxiliaryRightCommonRestrictionLocalValue
                  (AuxiliaryRightConsistencyBaseEdge.fiber e) ρ ℓ := by
    exact Fintype.sum_equiv
      (AuxiliaryRightConsistencyBaseEdge.equivSum (G := G) (r := r))
      (fun e : AuxiliaryRightConsistencyBaseEdge G r =>
        (auxiliaryRightConsistencyBaseWeight (G := G) (r := r)
          αRi αRf interWeight fiberWeight e : ℝ) *
          auxiliaryRightCommonRestrictionLocalValue e ρ ℓ)
      (fun e :
          Sum
            (G.V × FullAtlasInterPair G.b r)
            (G.V × FullAtlasFiberPair G.b r) =>
        match e with
        | Sum.inl e =>
            (αRi : ℝ) * (interWeight e : ℝ) *
              auxiliaryRightCommonRestrictionLocalValue
                (AuxiliaryRightConsistencyBaseEdge.inter e) ρ ℓ
        | Sum.inr e =>
            (αRf : ℝ) * (fiberWeight e : ℝ) *
              auxiliaryRightCommonRestrictionLocalValue
                (AuxiliaryRightConsistencyBaseEdge.fiber e) ρ ℓ)
      (by intro e; cases e <;> rfl)
  rw [hsum_equiv]
  simp only [Fintype.sum_sum_type]
  unfold auxiliaryRightCommonInterRestrictionValue
    auxiliaryRightCommonFiberRestrictionValue
  rw [Finset.mul_sum, Finset.mul_sum]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro e _he
    ring
  · apply Finset.sum_congr rfl
    intro e _he
    ring

/-- The normalized repaired left game value has the same exact inter/fiber decomposition. -/
theorem auxiliaryLeftCommonRestrictionGame_value_eq_inter_fiber_mix
    [Fintype (G.U × FullAtlasInterPair G.a r)]
    [Fintype (G.U × FullAtlasFiberPair G.a r)]
    {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (αLi αLf : NNReal)
    (interWeight : G.U × FullAtlasInterPair G.a r → NNReal)
    (fiberWeight : G.U × FullAtlasFiberPair G.a r → NNReal)
    (hα : (αLi : ℝ) + (αLf : ℝ) = 1)
    (hinter : (∑ e : G.U × FullAtlasInterPair G.a r, (interWeight e : ℝ)) = 1)
    (hfiber : (∑ e : G.U × FullAtlasFiberPair G.a r, (fiberWeight e : ℝ)) = 1)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) :
    (auxiliaryLeftCommonRestrictionGame (G := G) (r := r) hρ
        (auxiliaryLeftConsistencyBaseWeight (G := G) (r := r)
          αLi αLf interWeight fiberWeight)).val ℓ =
      (αLi : ℝ) * auxiliaryLeftCommonInterRestrictionValue interWeight ρ ℓ +
        (αLf : ℝ) * auxiliaryLeftCommonFiberRestrictionValue fiberWeight ρ ℓ := by
  have hbase :
      (∑ e : AuxiliaryLeftConsistencyBaseEdge G r,
        (auxiliaryLeftConsistencyBaseWeight (G := G) (r := r)
          αLi αLf interWeight fiberWeight e : ℝ)) = 1 := by
    rw [auxiliaryLeftConsistencyBaseWeight_sum_eq_inter_fiber_mix, hinter, hfiber]
    linarith
  rw [auxiliaryLeftCommonRestrictionGame_value_eq_restrictionValue
    hρ (auxiliaryLeftConsistencyBaseWeight (G := G) (r := r)
      αLi αLf interWeight fiberWeight) hbase]
  exact auxiliaryLeftCommonRestrictionValue_eq_inter_fiber_mix
    αLi αLf interWeight fiberWeight ρ ℓ

/-- The normalized repaired right game value has the same exact inter/fiber decomposition. -/
theorem auxiliaryRightCommonRestrictionGame_value_eq_inter_fiber_mix
    [Fintype (G.V × FullAtlasInterPair G.b r)]
    [Fintype (G.V × FullAtlasFiberPair G.b r)]
    {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (αRi αRf : NNReal)
    (interWeight : G.V × FullAtlasInterPair G.b r → NNReal)
    (fiberWeight : G.V × FullAtlasFiberPair G.b r → NNReal)
    (hα : (αRi : ℝ) + (αRf : ℝ) = 1)
    (hinter : (∑ e : G.V × FullAtlasInterPair G.b r, (interWeight e : ℝ)) = 1)
    (hfiber : (∑ e : G.V × FullAtlasFiberPair G.b r, (fiberWeight e : ℝ)) = 1)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) :
    (auxiliaryRightCommonRestrictionGame (G := G) (r := r) hρ
        (auxiliaryRightConsistencyBaseWeight (G := G) (r := r)
          αRi αRf interWeight fiberWeight)).val ℓ =
      (αRi : ℝ) * auxiliaryRightCommonInterRestrictionValue interWeight ρ ℓ +
        (αRf : ℝ) * auxiliaryRightCommonFiberRestrictionValue fiberWeight ρ ℓ := by
  have hbase :
      (∑ e : AuxiliaryRightConsistencyBaseEdge G r,
        (auxiliaryRightConsistencyBaseWeight (G := G) (r := r)
          αRi αRf interWeight fiberWeight e : ℝ)) = 1 := by
    rw [auxiliaryRightConsistencyBaseWeight_sum_eq_inter_fiber_mix, hinter, hfiber]
    linarith
  rw [auxiliaryRightCommonRestrictionGame_value_eq_restrictionValue
    hρ (auxiliaryRightConsistencyBaseWeight (G := G) (r := r)
      αRi αRf interWeight fiberWeight) hbase]
  exact auxiliaryRightCommonRestrictionValue_eq_inter_fiber_mix
    αRi αRf interWeight fiberWeight ρ ℓ

/-- Exact inter/fiber `ConsistencySplit` for the repaired chosen-weight auxiliary mixed value. -/
def auxiliaryCommonRestrictionMixedGrassmannConsistencySplit
    [Fintype (G.U × FullAtlasInterPair G.a r)]
    [Fintype (G.U × FullAtlasFiberPair G.a r)]
    [Fintype (G.V × FullAtlasInterPair G.b r)]
    [Fintype (G.V × FullAtlasFiberPair G.b r)]
    (K : ℝ)
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (αLi αLf αRi αRf : NNReal)
    (leftInterWeight : G.U × FullAtlasInterPair G.a r → NNReal)
    (leftFiberWeight : G.U × FullAtlasFiberPair G.a r → NNReal)
    (rightInterWeight : G.V × FullAtlasInterPair G.b r → NNReal)
    (rightFiberWeight : G.V × FullAtlasFiberPair G.b r → NNReal)
    (hleftα : (αLi : ℝ) + (αLf : ℝ) = 1)
    (hrightα : (αRi : ℝ) + (αRf : ℝ) = 1)
    (hleftInter : (∑ e : G.U × FullAtlasInterPair G.a r,
      (leftInterWeight e : ℝ)) = 1)
    (hleftFiber : (∑ e : G.U × FullAtlasFiberPair G.a r,
      (leftFiberWeight e : ℝ)) = 1)
    (hrightInter : (∑ e : G.V × FullAtlasInterPair G.b r,
      (rightInterWeight e : ℝ)) = 1)
    (hrightFiber : (∑ e : G.V × FullAtlasFiberPair G.b r,
      (rightFiberWeight e : ℝ)) = 1) :
    (mixedGrassmannUGChosenWeights K
      (auxiliaryLeftCommonRestrictionGame (G := G) (r := r) hρ
        (auxiliaryLeftConsistencyBaseWeight (G := G) (r := r)
          αLi αLf leftInterWeight leftFiberWeight)).val
      (auxiliaryRightCommonRestrictionGame (G := G) (r := r) hρ
        (auxiliaryRightConsistencyBaseWeight (G := G) (r := r)
          αRi αRf rightInterWeight rightFiberWeight)).val
      (auxiliaryProjectionGame (G := G) (r := r) ιA hρ).val).ConsistencySplit where
  αLi := (αLi : ℝ)
  αLf := (αLf : ℝ)
  αRi := (αRi : ℝ)
  αRf := (αRf : ℝ)
  leftInterConsistencyValue :=
    auxiliaryLeftCommonInterRestrictionValue leftInterWeight ρ
  leftFiberConsistencyValue :=
    auxiliaryLeftCommonFiberRestrictionValue leftFiberWeight ρ
  rightInterConsistencyValue :=
    auxiliaryRightCommonInterRestrictionValue rightInterWeight ρ
  rightFiberConsistencyValue :=
    auxiliaryRightCommonFiberRestrictionValue rightFiberWeight ρ
  leftWeights_sum := hleftα
  rightWeights_sum := hrightα
  leftMix := by
    intro ℓ
    exact auxiliaryLeftCommonRestrictionGame_value_eq_inter_fiber_mix
      hρ αLi αLf leftInterWeight leftFiberWeight
      hleftα hleftInter hleftFiber ℓ
  rightMix := by
    intro ℓ
    exact auxiliaryRightCommonRestrictionGame_value_eq_inter_fiber_mix
      hρ αRi αRf rightInterWeight rightFiberWeight
      hrightα hrightInter hrightFiber ℓ

end AffineProjectionQuotientEdge

end

end UniqueGames.ConstantRegime
