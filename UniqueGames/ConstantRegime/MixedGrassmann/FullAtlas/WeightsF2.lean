import UniqueGames.ConstantRegime.MixedGrassmann.FullAtlas.ComponentSplitF2

/-!
# Normalized auxiliary full-atlas component weights

This file instantiates the auxiliary full-atlas inter/fiber consistency split with the natural
uniform product distributions.  The product types are kept explicit so downstream endpoint code
does not trigger expensive dependent `Fintype` synthesis.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

local instance instFactNatPrimeTwo_mixedGrassmannAuxiliaryFullAtlasWeights :
    Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_mixedGrassmannAuxiliaryFullAtlasWeights : NeZero 2 :=
  ⟨by decide⟩

namespace AffineProjectionQuotientEdge

variable {D r R : ℕ} {G : AffineProjectionOuter 2 D}

/-- Uniform auxiliary left inter sampler over left vertices and full-atlas inter pairs. -/
def auxiliaryLeftFullAtlasInterWeight
    [Fintype (G.U × FullAtlasInterPair G.a r)]
    (e : G.U × FullAtlasInterPair G.a r) : NNReal :=
  uniformObservationWeight e

/-- Uniform auxiliary left fiber sampler over left vertices and full-atlas same-dual fibers. -/
def auxiliaryLeftFullAtlasFiberWeight
    [Fintype (G.U × FullAtlasFiberPair G.a r)]
    (e : G.U × FullAtlasFiberPair G.a r) : NNReal :=
  uniformObservationWeight e

/-- Uniform auxiliary right inter sampler over right vertices and full-atlas inter pairs. -/
def auxiliaryRightFullAtlasInterWeight
    [Fintype (G.V × FullAtlasInterPair G.b r)]
    (e : G.V × FullAtlasInterPair G.b r) : NNReal :=
  uniformObservationWeight e

/-- Uniform auxiliary right fiber sampler over right vertices and full-atlas same-dual fibers. -/
def auxiliaryRightFullAtlasFiberWeight
    [Fintype (G.V × FullAtlasFiberPair G.b r)]
    (e : G.V × FullAtlasFiberPair G.b r) : NNReal :=
  uniformObservationWeight e

theorem auxiliaryLeftFullAtlasInterWeight_sum_eq_one
    [Fintype (G.U × FullAtlasInterPair G.a r)]
    [Nonempty (G.U × FullAtlasInterPair G.a r)] :
    (∑ e : G.U × FullAtlasInterPair G.a r,
      (auxiliaryLeftFullAtlasInterWeight (G := G) (r := r) e : ℝ)) = 1 := by
  simpa [auxiliaryLeftFullAtlasInterWeight] using
    (uniformObservationWeight_sum_eq_one
      (Patch := G.U × FullAtlasInterPair G.a r))

theorem auxiliaryLeftFullAtlasFiberWeight_sum_eq_one
    [Fintype (G.U × FullAtlasFiberPair G.a r)]
    [Nonempty (G.U × FullAtlasFiberPair G.a r)] :
    (∑ e : G.U × FullAtlasFiberPair G.a r,
      (auxiliaryLeftFullAtlasFiberWeight (G := G) (r := r) e : ℝ)) = 1 := by
  simpa [auxiliaryLeftFullAtlasFiberWeight] using
    (uniformObservationWeight_sum_eq_one
      (Patch := G.U × FullAtlasFiberPair G.a r))

theorem auxiliaryRightFullAtlasInterWeight_sum_eq_one
    [Fintype (G.V × FullAtlasInterPair G.b r)]
    [Nonempty (G.V × FullAtlasInterPair G.b r)] :
    (∑ e : G.V × FullAtlasInterPair G.b r,
      (auxiliaryRightFullAtlasInterWeight (G := G) (r := r) e : ℝ)) = 1 := by
  simpa [auxiliaryRightFullAtlasInterWeight] using
    (uniformObservationWeight_sum_eq_one
      (Patch := G.V × FullAtlasInterPair G.b r))

theorem auxiliaryRightFullAtlasFiberWeight_sum_eq_one
    [Fintype (G.V × FullAtlasFiberPair G.b r)]
    [Nonempty (G.V × FullAtlasFiberPair G.b r)] :
    (∑ e : G.V × FullAtlasFiberPair G.b r,
      (auxiliaryRightFullAtlasFiberWeight (G := G) (r := r) e : ℝ)) = 1 := by
  simpa [auxiliaryRightFullAtlasFiberWeight] using
    (uniformObservationWeight_sum_eq_one
      (Patch := G.V × FullAtlasFiberPair G.b r))

/-- A normalized deterministic UG has value at most one for every labeling. -/
theorem ug_val_le_one_of_tot_eq_one
    {V Label E : Type*} [Fintype V] [Fintype E] [DecidableEq Label]
    (H : Games.Unique.UG V Label E)
    (htot : (H.tot : ℝ) = 1)
    (ℓ : V → Label) :
    H.val ℓ ≤ 1 := by
  classical
  have hpos : (0 : ℝ) < (H.tot : ℝ) := by
    rw [htot]
    norm_num
  rw [Games.Unique.UG.val_eq_div_of_tot_pos (G := H) (ℓ := ℓ) hpos, htot, div_one]
  have hsat : (H.satWeight ℓ : ℝ) ≤ (H.tot : ℝ) := by
    exact_mod_cast H.satWeight_le_tot ℓ
  linarith

theorem auxiliaryLeftFullAtlasUniformBaseWeight_sum_eq_one
    [Fintype (G.U × FullAtlasInterPair G.a r)]
    [Fintype (G.U × FullAtlasFiberPair G.a r)]
    [Nonempty (G.U × FullAtlasInterPair G.a r)]
    [Nonempty (G.U × FullAtlasFiberPair G.a r)]
    (αLi αLf : NNReal)
    (hα : (αLi : ℝ) + (αLf : ℝ) = 1) :
    (∑ e : AuxiliaryLeftConsistencyBaseEdge G r,
        (auxiliaryLeftConsistencyBaseWeight (G := G) (r := r)
          αLi αLf
          (auxiliaryLeftFullAtlasInterWeight (G := G) (r := r))
          (auxiliaryLeftFullAtlasFiberWeight (G := G) (r := r)) e : ℝ)) = 1 := by
  rw [auxiliaryLeftConsistencyBaseWeight_sum_eq_inter_fiber_mix,
    auxiliaryLeftFullAtlasInterWeight_sum_eq_one,
    auxiliaryLeftFullAtlasFiberWeight_sum_eq_one]
  linarith

theorem auxiliaryRightFullAtlasUniformBaseWeight_sum_eq_one
    [Fintype (G.V × FullAtlasInterPair G.b r)]
    [Fintype (G.V × FullAtlasFiberPair G.b r)]
    [Nonempty (G.V × FullAtlasInterPair G.b r)]
    [Nonempty (G.V × FullAtlasFiberPair G.b r)]
    (αRi αRf : NNReal)
    (hα : (αRi : ℝ) + (αRf : ℝ) = 1) :
    (∑ e : AuxiliaryRightConsistencyBaseEdge G r,
        (auxiliaryRightConsistencyBaseWeight (G := G) (r := r)
          αRi αRf
          (auxiliaryRightFullAtlasInterWeight (G := G) (r := r))
          (auxiliaryRightFullAtlasFiberWeight (G := G) (r := r)) e : ℝ)) = 1 := by
  rw [auxiliaryRightConsistencyBaseWeight_sum_eq_inter_fiber_mix,
    auxiliaryRightFullAtlasInterWeight_sum_eq_one,
    auxiliaryRightFullAtlasFiberWeight_sum_eq_one]
  linarith

theorem auxiliaryLeftConsistencyGame_uniform_val_le_one
    [Fintype (G.U × FullAtlasInterPair G.a r)]
    [Fintype (G.U × FullAtlasFiberPair G.a r)]
    [Nonempty (G.U × FullAtlasInterPair G.a r)]
    [Nonempty (G.U × FullAtlasFiberPair G.a r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (αLi αLf : NNReal)
    (hα : (αLi : ℝ) + (αLf : ℝ) = 1)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) :
    (auxiliaryLeftConsistencyGame (G := G) (r := r) ιA hρ
        (auxiliaryLeftConsistencyBaseWeight (G := G) (r := r)
          αLi αLf
          (auxiliaryLeftFullAtlasInterWeight (G := G) (r := r))
          (auxiliaryLeftFullAtlasFiberWeight (G := G) (r := r)))).val ℓ ≤ 1 := by
  exact ug_val_le_one_of_tot_eq_one
    (auxiliaryLeftConsistencyGame (G := G) (r := r) ιA hρ
      (auxiliaryLeftConsistencyBaseWeight (G := G) (r := r)
        αLi αLf
        (auxiliaryLeftFullAtlasInterWeight (G := G) (r := r))
        (auxiliaryLeftFullAtlasFiberWeight (G := G) (r := r))))
    (auxiliaryLeftConsistencyGame_tot_eq_one (G := G) (r := r) ιA hρ
      (auxiliaryLeftConsistencyBaseWeight (G := G) (r := r)
        αLi αLf
        (auxiliaryLeftFullAtlasInterWeight (G := G) (r := r))
        (auxiliaryLeftFullAtlasFiberWeight (G := G) (r := r)))
      (auxiliaryLeftFullAtlasUniformBaseWeight_sum_eq_one
        (G := G) (r := r) αLi αLf hα))
    ℓ

theorem auxiliaryRightConsistencyGame_uniform_val_le_one
    [Fintype (G.V × FullAtlasInterPair G.b r)]
    [Fintype (G.V × FullAtlasFiberPair G.b r)]
    [Nonempty (G.V × FullAtlasInterPair G.b r)]
    [Nonempty (G.V × FullAtlasFiberPair G.b r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (αRi αRf : NNReal)
    (hα : (αRi : ℝ) + (αRf : ℝ) = 1)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) :
    (auxiliaryRightConsistencyGame (G := G) (r := r) ιA hρ
        (auxiliaryRightConsistencyBaseWeight (G := G) (r := r)
          αRi αRf
          (auxiliaryRightFullAtlasInterWeight (G := G) (r := r))
          (auxiliaryRightFullAtlasFiberWeight (G := G) (r := r)))).val ℓ ≤ 1 := by
  exact ug_val_le_one_of_tot_eq_one
    (auxiliaryRightConsistencyGame (G := G) (r := r) ιA hρ
      (auxiliaryRightConsistencyBaseWeight (G := G) (r := r)
        αRi αRf
        (auxiliaryRightFullAtlasInterWeight (G := G) (r := r))
        (auxiliaryRightFullAtlasFiberWeight (G := G) (r := r))))
    (auxiliaryRightConsistencyGame_tot_eq_one (G := G) (r := r) ιA hρ
      (auxiliaryRightConsistencyBaseWeight (G := G) (r := r)
        αRi αRf
        (auxiliaryRightFullAtlasInterWeight (G := G) (r := r))
        (auxiliaryRightFullAtlasFiberWeight (G := G) (r := r)))
      (auxiliaryRightFullAtlasUniformBaseWeight_sum_eq_one
        (G := G) (r := r) αRi αRf hα))
    ℓ

theorem auxiliaryLeftInterConsistencyValue_uniform_le_one
    [Fintype (G.U × FullAtlasInterPair G.a r)]
    [Nonempty (G.U × FullAtlasInterPair G.a r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) :
    auxiliaryLeftInterConsistencyValue (G := G) (r := r) ιA hρ
        (auxiliaryLeftFullAtlasInterWeight (G := G) (r := r)) ℓ
      ≤ 1 := by
  exact auxiliaryLeftInterConsistencyValue_le_one
    (G := G) (r := r) ιA hρ
    (auxiliaryLeftFullAtlasInterWeight (G := G) (r := r))
    (auxiliaryLeftFullAtlasInterWeight_sum_eq_one (G := G) (r := r)) ℓ

theorem auxiliaryLeftFiberConsistencyValue_uniform_le_one
    [Fintype (G.U × FullAtlasFiberPair G.a r)]
    [Nonempty (G.U × FullAtlasFiberPair G.a r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) :
    auxiliaryLeftFiberConsistencyValue (G := G) (r := r) ιA hρ
        (auxiliaryLeftFullAtlasFiberWeight (G := G) (r := r)) ℓ
      ≤ 1 := by
  exact auxiliaryLeftFiberConsistencyValue_le_one
    (G := G) (r := r) ιA hρ
    (auxiliaryLeftFullAtlasFiberWeight (G := G) (r := r))
    (auxiliaryLeftFullAtlasFiberWeight_sum_eq_one (G := G) (r := r)) ℓ

theorem auxiliaryRightInterConsistencyValue_uniform_le_one
    [Fintype (G.V × FullAtlasInterPair G.b r)]
    [Nonempty (G.V × FullAtlasInterPair G.b r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) :
    auxiliaryRightInterConsistencyValue (G := G) (r := r) ιA hρ
        (auxiliaryRightFullAtlasInterWeight (G := G) (r := r)) ℓ
      ≤ 1 := by
  exact auxiliaryRightInterConsistencyValue_le_one
    (G := G) (r := r) ιA hρ
    (auxiliaryRightFullAtlasInterWeight (G := G) (r := r))
    (auxiliaryRightFullAtlasInterWeight_sum_eq_one (G := G) (r := r)) ℓ

theorem auxiliaryRightFiberConsistencyValue_uniform_le_one
    [Fintype (G.V × FullAtlasFiberPair G.b r)]
    [Nonempty (G.V × FullAtlasFiberPair G.b r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) :
    auxiliaryRightFiberConsistencyValue (G := G) (r := r) ιA hρ
        (auxiliaryRightFullAtlasFiberWeight (G := G) (r := r)) ℓ
      ≤ 1 := by
  exact auxiliaryRightFiberConsistencyValue_le_one
    (G := G) (r := r) ιA hρ
    (auxiliaryRightFullAtlasFiberWeight (G := G) (r := r))
    (auxiliaryRightFullAtlasFiberWeight_sum_eq_one (G := G) (r := r)) ℓ

/--
Auxiliary full-atlas consistency split using uniform product samplers and arbitrary normalized
inter/fiber mixture weights.
-/
def auxiliaryFullAtlasUniformMixedGrassmannConsistencySplit
    [Fintype (G.U × FullAtlasInterPair G.a r)]
    [Fintype (G.U × FullAtlasFiberPair G.a r)]
    [Fintype (G.V × FullAtlasInterPair G.b r)]
    [Fintype (G.V × FullAtlasFiberPair G.b r)]
    [Nonempty (G.U × FullAtlasInterPair G.a r)]
    [Nonempty (G.U × FullAtlasFiberPair G.a r)]
    [Nonempty (G.V × FullAtlasInterPair G.b r)]
    [Nonempty (G.V × FullAtlasFiberPair G.b r)]
    (K : ℝ)
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (αLi αLf αRi αRf : NNReal)
    (hleftα : (αLi : ℝ) + (αLf : ℝ) = 1)
    (hrightα : (αRi : ℝ) + (αRf : ℝ) = 1) :
    (mixedGrassmannUGChosenWeights K
      (auxiliaryLeftConsistencyGame (G := G) (r := r) ιA hρ
        (auxiliaryLeftConsistencyBaseWeight (G := G) (r := r)
          αLi αLf
          (auxiliaryLeftFullAtlasInterWeight (G := G) (r := r))
          (auxiliaryLeftFullAtlasFiberWeight (G := G) (r := r)))).val
      (auxiliaryRightConsistencyGame (G := G) (r := r) ιA hρ
        (auxiliaryRightConsistencyBaseWeight (G := G) (r := r)
          αRi αRf
          (auxiliaryRightFullAtlasInterWeight (G := G) (r := r))
          (auxiliaryRightFullAtlasFiberWeight (G := G) (r := r)))).val
      (auxiliaryProjectionGame (G := G) (r := r) ιA hρ).val).ConsistencySplit :=
  auxiliaryFullAtlasMixedGrassmannConsistencySplit
    (G := G) (r := r) (R := R) K ιA hρ
    αLi αLf αRi αRf
    (auxiliaryLeftFullAtlasInterWeight (G := G) (r := r))
    (auxiliaryLeftFullAtlasFiberWeight (G := G) (r := r))
    (auxiliaryRightFullAtlasInterWeight (G := G) (r := r))
    (auxiliaryRightFullAtlasFiberWeight (G := G) (r := r))
    hleftα hrightα
    (auxiliaryLeftFullAtlasInterWeight_sum_eq_one (G := G) (r := r))
    (auxiliaryLeftFullAtlasFiberWeight_sum_eq_one (G := G) (r := r))
    (auxiliaryRightFullAtlasInterWeight_sum_eq_one (G := G) (r := r))
    (auxiliaryRightFullAtlasFiberWeight_sum_eq_one (G := G) (r := r))

/-- The canonical half weight as an `NNReal`, used for the balanced inter/fiber split. -/
def auxiliaryFullAtlasHalfWeight : NNReal :=
  ⟨1 / 2, by norm_num⟩

@[simp]
theorem auxiliaryFullAtlasHalfWeight_coe :
    (auxiliaryFullAtlasHalfWeight : ℝ) = 1 / 2 :=
  rfl

theorem auxiliaryFullAtlasHalfWeight_sum :
    (auxiliaryFullAtlasHalfWeight : ℝ) +
      (auxiliaryFullAtlasHalfWeight : ℝ) = 1 := by
  norm_num

theorem auxiliaryFullAtlasHalfWeight_pos :
    0 < (auxiliaryFullAtlasHalfWeight : ℝ) := by
  norm_num

/--
Balanced auxiliary full-atlas consistency split with uniform product samplers and half/half
inter/fiber mixtures on both sides.
-/
def auxiliaryFullAtlasUniformHalfMixedGrassmannConsistencySplit
    [Fintype (G.U × FullAtlasInterPair G.a r)]
    [Fintype (G.U × FullAtlasFiberPair G.a r)]
    [Fintype (G.V × FullAtlasInterPair G.b r)]
    [Fintype (G.V × FullAtlasFiberPair G.b r)]
    [Nonempty (G.U × FullAtlasInterPair G.a r)]
    [Nonempty (G.U × FullAtlasFiberPair G.a r)]
    [Nonempty (G.V × FullAtlasInterPair G.b r)]
    [Nonempty (G.V × FullAtlasFiberPair G.b r)]
    (K : ℝ)
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1) :
    (mixedGrassmannUGChosenWeights K
      (auxiliaryLeftConsistencyGame (G := G) (r := r) ιA hρ
        (auxiliaryLeftConsistencyBaseWeight (G := G) (r := r)
          auxiliaryFullAtlasHalfWeight auxiliaryFullAtlasHalfWeight
          (auxiliaryLeftFullAtlasInterWeight (G := G) (r := r))
          (auxiliaryLeftFullAtlasFiberWeight (G := G) (r := r)))).val
      (auxiliaryRightConsistencyGame (G := G) (r := r) ιA hρ
        (auxiliaryRightConsistencyBaseWeight (G := G) (r := r)
          auxiliaryFullAtlasHalfWeight auxiliaryFullAtlasHalfWeight
          (auxiliaryRightFullAtlasInterWeight (G := G) (r := r))
          (auxiliaryRightFullAtlasFiberWeight (G := G) (r := r)))).val
      (auxiliaryProjectionGame (G := G) (r := r) ιA hρ).val).ConsistencySplit :=
  auxiliaryFullAtlasUniformMixedGrassmannConsistencySplit
    (G := G) (r := r) (R := R) K ιA hρ
    auxiliaryFullAtlasHalfWeight auxiliaryFullAtlasHalfWeight
    auxiliaryFullAtlasHalfWeight auxiliaryFullAtlasHalfWeight
    auxiliaryFullAtlasHalfWeight_sum auxiliaryFullAtlasHalfWeight_sum

/--
Side constant that absorbs the full-atlas robust inter/fiber coefficients for the balanced
half/half split.
-/
def auxiliaryFullAtlasHalfSideK (r : ℕ) : ℝ :=
  4 * GrassmannAgreement.robustGrassmannConstantF2WithBase 14 (Nat.succ r - 1) + 2

/--
Global constant for the balanced auxiliary full-atlas split.  The left projection transfer pays
for the full left-atlas patch cardinality; the right projection transfer is exact.
-/
def auxiliaryFullAtlasHalfGlobalK
    (G : AffineProjectionOuter 2 D) (r : ℕ) : ℝ :=
  max
    ((Fintype.card (QuotientPatch 2 G.a r) : ℝ) * auxiliaryFullAtlasHalfSideK r)
    (auxiliaryFullAtlasHalfSideK r)

theorem halfWeight_absorbs_inter_fiber_coefficients
    {C : ℝ} (hC0 : 0 ≤ C) :
    max
        (C / (auxiliaryFullAtlasHalfWeight : ℝ))
        ((2 * C + 1) / (auxiliaryFullAtlasHalfWeight : ℝ))
      ≤ 4 * C + 2 := by
  rw [auxiliaryFullAtlasHalfWeight_coe]
  have hleft : C / (1 / 2 : ℝ) ≤ 4 * C + 2 := by
    ring_nf
    nlinarith
  have hright : (2 * C + 1) / (1 / 2 : ℝ) = 4 * C + 2 := by
    ring_nf
  rw [hright]
  exact max_le hleft le_rfl

theorem auxiliaryFullAtlasHalfSideK_absorbs_robustConstant :
    max
        (GrassmannAgreement.robustGrassmannConstantF2WithBase 14
            (Nat.succ r - 1) / (auxiliaryFullAtlasHalfWeight : ℝ))
        ((2 * GrassmannAgreement.robustGrassmannConstantF2WithBase 14
            (Nat.succ r - 1) + 1) / (auxiliaryFullAtlasHalfWeight : ℝ))
      ≤ auxiliaryFullAtlasHalfSideK r := by
  exact halfWeight_absorbs_inter_fiber_coefficients
    (GrassmannAgreement.robustGrassmannConstantF2WithBase_nonneg (by norm_num)
      (Nat.succ r - 1))

theorem auxiliaryFullAtlasHalfSideK_nonneg :
    0 ≤ auxiliaryFullAtlasHalfSideK r := by
  have hC0 :
      0 ≤ GrassmannAgreement.robustGrassmannConstantF2WithBase 14
        (Nat.succ r - 1) :=
    GrassmannAgreement.robustGrassmannConstantF2WithBase_nonneg (by norm_num)
      (Nat.succ r - 1)
  unfold auxiliaryFullAtlasHalfSideK
  nlinarith

theorem auxiliaryFullAtlasHalfGlobalK_nonneg :
    0 ≤ auxiliaryFullAtlasHalfGlobalK G r := by
  have hside : 0 ≤ auxiliaryFullAtlasHalfSideK r :=
    auxiliaryFullAtlasHalfSideK_nonneg (r := r)
  have hleft :
      0 ≤ (Fintype.card (QuotientPatch 2 G.a r) : ℝ) *
        auxiliaryFullAtlasHalfSideK r := by
    exact mul_nonneg (by positivity) hside
  unfold auxiliaryFullAtlasHalfGlobalK
  exact le_trans hleft (le_max_left _ _)

theorem auxiliaryFullAtlasHalfGlobalK_left :
    (Fintype.card (QuotientPatch 2 G.a r) : ℝ) *
        auxiliaryFullAtlasHalfSideK r
      ≤ auxiliaryFullAtlasHalfGlobalK G r := by
  exact le_max_left _ _

theorem auxiliaryFullAtlasHalfGlobalK_right :
    auxiliaryFullAtlasHalfSideK r ≤ auxiliaryFullAtlasHalfGlobalK G r := by
  exact le_max_right _ _

end AffineProjectionQuotientEdge

end

end UniqueGames.ConstantRegime
