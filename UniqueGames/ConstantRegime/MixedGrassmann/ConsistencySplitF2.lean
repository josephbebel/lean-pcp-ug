import UniqueGames.ConstantRegime.MixedGrassmann.FourConsistencyF2

/-!
# Derived inter/fiber consistency split bookkeeping

The public native mixed game stays a three-component object.  This file proves
the scalar bookkeeping that lets the proof use two logical consistency
subcomponents, inter-dual-image agreement and same-dual-image fiber coherence, while feeding a
single left/right consistency value into the existing mixed-value theorem.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

namespace MixedGrassmannUG

variable {Labeling : Type*} (M : MixedGrassmannUG Labeling)

/--
Derived left/right consistency split for the native three-component mixed Grassmann game.

The native `MixedGrassmannUG` remains unchanged; this structure records, externally, that each
native side-consistency value is a weighted mixture of an inter-dual-image value and a
same-dual-image fiber-coherence value.
-/
structure ConsistencySplit where
  αLi : ℝ
  αLf : ℝ
  αRi : ℝ
  αRf : ℝ
  leftInterConsistencyValue : Labeling → ℝ
  leftFiberConsistencyValue : Labeling → ℝ
  rightInterConsistencyValue : Labeling → ℝ
  rightFiberConsistencyValue : Labeling → ℝ
  leftWeights_sum : αLi + αLf = 1
  rightWeights_sum : αRi + αRf = 1
  leftMix :
    ∀ ℓ,
      M.leftConsistencyValue ℓ =
        αLi * leftInterConsistencyValue ℓ + αLf * leftFiberConsistencyValue ℓ
  rightMix :
    ∀ ℓ,
      M.rightConsistencyValue ℓ =
        αRi * rightInterConsistencyValue ℓ + αRf * rightFiberConsistencyValue ℓ

namespace ConsistencySplit

variable {M}
variable (S : M.ConsistencySplit)

/-- Left native consistency value as an inter/fiber mixture. -/
theorem leftConsistencyValue_eq_inter_fiber_mix (ℓ : Labeling) :
    M.leftConsistencyValue ℓ =
      S.αLi * S.leftInterConsistencyValue ℓ + S.αLf * S.leftFiberConsistencyValue ℓ :=
  S.leftMix ℓ

/-- Right native consistency value as an inter/fiber mixture. -/
theorem rightConsistencyValue_eq_inter_fiber_mix (ℓ : Labeling) :
    M.rightConsistencyValue ℓ =
      S.αRi * S.rightInterConsistencyValue ℓ + S.αRf * S.rightFiberConsistencyValue ℓ :=
  S.rightMix ℓ

end ConsistencySplit

end MixedGrassmannUG

/--
If a side consistency value is a convex mixture of inter and fiber consistency values, then the
representative-aggregation miss bound
`C * (1 - Vi) + (2*C + 1) * (1 - Vf)` is controlled by a single larger deficit
`K * (1 - V)`.
-/
theorem splitMiss_le_singleConsistencyDeficit
    {Vi Vf V αi αf C K : ℝ}
    (hsum : αi + αf = 1)
    (hV : V = αi * Vi + αf * Vf)
    (hK_i : C ≤ K * αi)
    (hK_f : 2 * C + 1 ≤ K * αf)
    (hVi1 : Vi ≤ 1)
    (hVf1 : Vf ≤ 1) :
    C * (1 - Vi) + (2 * C + 1) * (1 - Vf) ≤ K * (1 - V) := by
  have hDi0 : 0 ≤ 1 - Vi := by linarith
  have hDf0 : 0 ≤ 1 - Vf := by linarith
  have hKi :
      C * (1 - Vi) ≤ K * αi * (1 - Vi) :=
    mul_le_mul_of_nonneg_right hK_i hDi0
  have hKf :
      (2 * C + 1) * (1 - Vf) ≤ K * αf * (1 - Vf) :=
    mul_le_mul_of_nonneg_right hK_f hDf0
  calc
    C * (1 - Vi) + (2 * C + 1) * (1 - Vf)
        ≤ K * αi * (1 - Vi) + K * αf * (1 - Vf) := by
          nlinarith
    _ = K * (1 - V) := by
          rw [hV]
          calc
            K * αi * (1 - Vi) + K * αf * (1 - Vf)
                = K * ((αi + αf) - (αi * Vi + αf * Vf)) := by
                  ring
            _ = K * (1 - (αi * Vi + αf * Vf)) := by
                  rw [hsum]

/--
Convenient max-coefficient instantiation of `splitMiss_le_singleConsistencyDeficit`.
The caller only needs positivity of the split weights and one max-coefficient domination.
-/
theorem splitMiss_le_singleConsistencyDeficit_of_max
    {Vi Vf V αi αf C K : ℝ}
    (hαi0 : 0 < αi)
    (hαf0 : 0 < αf)
    (hsum : αi + αf = 1)
    (hV : V = αi * Vi + αf * Vf)
    (hK :
      max (C / αi) ((2 * C + 1) / αf) ≤ K)
    (hVi1 : Vi ≤ 1)
    (hVf1 : Vf ≤ 1) :
    C * (1 - Vi) + (2 * C + 1) * (1 - Vf) ≤ K * (1 - V) := by
  have hKi_div : C / αi ≤ K := le_trans (le_max_left _ _) hK
  have hKf_div : (2 * C + 1) / αf ≤ K := le_trans (le_max_right _ _) hK
  have hK_i : C ≤ K * αi := by
    rw [div_le_iff₀ hαi0] at hKi_div
    nlinarith
  have hK_f : 2 * C + 1 ≤ K * αf := by
    rw [div_le_iff₀ hαf0] at hKf_div
    nlinarith
  exact splitMiss_le_singleConsistencyDeficit
    hsum hV hK_i hK_f hVi1 hVf1

/--
Abstract one-side form: if representative aggregation gives separate inter/fiber deficits and
the side value is their weighted mixture, then the side missed mass satisfies the existing
single-consistency-deficit shape.
-/
theorem sideMiss_le_splitConsistencyDeficit
    {miss Vi Vf V αi αf C K : ℝ}
    (hmiss :
      miss ≤ C * (1 - Vi) + (2 * C + 1) * (1 - Vf))
    (hsum : αi + αf = 1)
    (hV : V = αi * Vi + αf * Vf)
    (hK_i : C ≤ K * αi)
    (hK_f : 2 * C + 1 ≤ K * αf)
    (hVi1 : Vi ≤ 1)
    (hVf1 : Vf ≤ 1) :
    miss ≤ K * (1 - V) := by
  exact le_trans hmiss
    (splitMiss_le_singleConsistencyDeficit
      hsum hV hK_i hK_f hVi1 hVf1)

/-- Same as `sideMiss_le_splitConsistencyDeficit`, with the coefficient selected by a max. -/
theorem sideMiss_le_splitConsistencyDeficit_of_max
    {miss Vi Vf V αi αf C K : ℝ}
    (hmiss :
      miss ≤ C * (1 - Vi) + (2 * C + 1) * (1 - Vf))
    (hαi0 : 0 < αi)
    (hαf0 : 0 < αf)
    (hsum : αi + αf = 1)
    (hV : V = αi * Vi + αf * Vf)
    (hK :
      max (C / αi) ((2 * C + 1) / αf) ≤ K)
    (hVi1 : Vi ≤ 1)
    (hVf1 : Vf ≤ 1) :
    miss ≤ K * (1 - V) := by
  exact le_trans hmiss
    (splitMiss_le_singleConsistencyDeficit_of_max
      hαi0 hαf0 hsum hV hK hVi1 hVf1)

theorem leftMiss_le_splitConsistencyDeficit
    {leftMiss leftInterValue leftFiberValue leftConsistencyValue αLi αLf C KLeft : ℝ}
    (hmiss :
      leftMiss ≤
        C * (1 - leftInterValue) + (2 * C + 1) * (1 - leftFiberValue))
    (hsum : αLi + αLf = 1)
    (hmix :
      leftConsistencyValue =
        αLi * leftInterValue + αLf * leftFiberValue)
    (hK_i : C ≤ KLeft * αLi)
    (hK_f : 2 * C + 1 ≤ KLeft * αLf)
    (hInter1 : leftInterValue ≤ 1)
    (hFiber1 : leftFiberValue ≤ 1) :
    leftMiss ≤ KLeft * (1 - leftConsistencyValue) := by
  exact sideMiss_le_splitConsistencyDeficit
    hmiss hsum hmix hK_i hK_f
    hInter1 hFiber1

theorem rightMiss_le_splitConsistencyDeficit
    {rightMiss rightInterValue rightFiberValue rightConsistencyValue αRi αRf C KRight : ℝ}
    (hmiss :
      rightMiss ≤
        C * (1 - rightInterValue) + (2 * C + 1) * (1 - rightFiberValue))
    (hsum : αRi + αRf = 1)
    (hmix :
      rightConsistencyValue =
        αRi * rightInterValue + αRf * rightFiberValue)
    (hK_i : C ≤ KRight * αRi)
    (hK_f : 2 * C + 1 ≤ KRight * αRf)
    (hInter1 : rightInterValue ≤ 1)
    (hFiber1 : rightFiberValue ≤ 1) :
    rightMiss ≤ KRight * (1 - rightConsistencyValue) := by
  exact sideMiss_le_splitConsistencyDeficit
    hmiss hsum hmix hK_i hK_f
    hInter1 hFiber1

theorem sideMiss_le_globalK
    {miss KSide K sideConsistencyValue : ℝ}
    (hmiss : miss ≤ KSide * (1 - sideConsistencyValue))
    (hK : KSide ≤ K)
    (hside1 : sideConsistencyValue ≤ 1) :
    miss ≤ K * (1 - sideConsistencyValue) := by
  have hdef0 : 0 ≤ 1 - sideConsistencyValue := by linarith
  exact le_trans hmiss (mul_le_mul_of_nonneg_right hK hdef0)

theorem leftMiss_le_globalK
    {leftMiss KLeft K leftConsistencyValue : ℝ}
    (hmiss : leftMiss ≤ KLeft * (1 - leftConsistencyValue))
    (hK : KLeft ≤ K)
    (hleft1 : leftConsistencyValue ≤ 1) :
    leftMiss ≤ K * (1 - leftConsistencyValue) :=
  sideMiss_le_globalK hmiss hK hleft1

theorem rightMiss_le_globalK
    {rightMiss KRight K rightConsistencyValue : ℝ}
    (hmiss : rightMiss ≤ KRight * (1 - rightConsistencyValue))
    (hK : KRight ≤ K)
    (hright1 : rightConsistencyValue ≤ 1) :
    rightMiss ≤ K * (1 - rightConsistencyValue) :=
  sideMiss_le_globalK hmiss hK hright1

namespace MixedGrassmannUG

namespace ConsistencySplit

variable {Labeling : Type*} {M : MixedGrassmannUG Labeling}
variable (S : M.ConsistencySplit)

/--
Object-level left miss absorption from representative inter/fiber losses into the native left
consistency deficit.
-/
theorem leftMiss_le_splitConsistencyDeficit
    (ℓ : Labeling)
    {leftMiss C KLeft : ℝ}
    (hmiss :
      leftMiss ≤
        C * (1 - S.leftInterConsistencyValue ℓ) +
          (2 * C + 1) * (1 - S.leftFiberConsistencyValue ℓ))
    (hK_i : C ≤ KLeft * S.αLi)
    (hK_f : 2 * C + 1 ≤ KLeft * S.αLf)
    (hInter1 : S.leftInterConsistencyValue ℓ ≤ 1)
    (hFiber1 : S.leftFiberConsistencyValue ℓ ≤ 1) :
    leftMiss ≤ KLeft * (1 - M.leftConsistencyValue ℓ) := by
  exact ConstantRegime.leftMiss_le_splitConsistencyDeficit
    hmiss S.leftWeights_sum (S.leftConsistencyValue_eq_inter_fiber_mix ℓ)
    hK_i hK_f hInter1 hFiber1

/--
Object-level right miss absorption from representative inter/fiber losses into the native right
consistency deficit.
-/
theorem rightMiss_le_splitConsistencyDeficit
    (ℓ : Labeling)
    {rightMiss C KRight : ℝ}
    (hmiss :
      rightMiss ≤
        C * (1 - S.rightInterConsistencyValue ℓ) +
          (2 * C + 1) * (1 - S.rightFiberConsistencyValue ℓ))
    (hK_i : C ≤ KRight * S.αRi)
    (hK_f : 2 * C + 1 ≤ KRight * S.αRf)
    (hInter1 : S.rightInterConsistencyValue ℓ ≤ 1)
    (hFiber1 : S.rightFiberConsistencyValue ℓ ≤ 1) :
    rightMiss ≤ KRight * (1 - M.rightConsistencyValue ℓ) := by
  exact ConstantRegime.rightMiss_le_splitConsistencyDeficit
    hmiss S.rightWeights_sum (S.rightConsistencyValue_eq_inter_fiber_mix ℓ)
    hK_i hK_f hInter1 hFiber1

/--
Max-coefficient form of left miss absorption.  This is the direct choice
`KLeft = max (C / αLi) ((2*C+1) / αLf)`, weakened to any larger `KLeft`.
-/
theorem leftMiss_le_splitConsistencyDeficit_of_max
    (ℓ : Labeling)
    {leftMiss C KLeft : ℝ}
    (hmiss :
      leftMiss ≤
        C * (1 - S.leftInterConsistencyValue ℓ) +
          (2 * C + 1) * (1 - S.leftFiberConsistencyValue ℓ))
    (hαLi0 : 0 < S.αLi)
    (hαLf0 : 0 < S.αLf)
    (hK :
      max (C / S.αLi) ((2 * C + 1) / S.αLf) ≤ KLeft)
    (hInter1 : S.leftInterConsistencyValue ℓ ≤ 1)
    (hFiber1 : S.leftFiberConsistencyValue ℓ ≤ 1) :
    leftMiss ≤ KLeft * (1 - M.leftConsistencyValue ℓ) := by
  exact sideMiss_le_splitConsistencyDeficit_of_max
    hmiss hαLi0 hαLf0 S.leftWeights_sum (S.leftConsistencyValue_eq_inter_fiber_mix ℓ)
    hK hInter1 hFiber1

/--
Max-coefficient form of right miss absorption.  This is the direct choice
`KRight = max (C / αRi) ((2*C+1) / αRf)`, weakened to any larger `KRight`.
-/
theorem rightMiss_le_splitConsistencyDeficit_of_max
    (ℓ : Labeling)
    {rightMiss C KRight : ℝ}
    (hmiss :
      rightMiss ≤
        C * (1 - S.rightInterConsistencyValue ℓ) +
          (2 * C + 1) * (1 - S.rightFiberConsistencyValue ℓ))
    (hαRi0 : 0 < S.αRi)
    (hαRf0 : 0 < S.αRf)
    (hK :
      max (C / S.αRi) ((2 * C + 1) / S.αRf) ≤ KRight)
    (hInter1 : S.rightInterConsistencyValue ℓ ≤ 1)
    (hFiber1 : S.rightFiberConsistencyValue ℓ ≤ 1) :
    rightMiss ≤ KRight * (1 - M.rightConsistencyValue ℓ) := by
  exact sideMiss_le_splitConsistencyDeficit_of_max
    hmiss hαRi0 hαRf0 S.rightWeights_sum (S.rightConsistencyValue_eq_inter_fiber_mix ℓ)
    hK hInter1 hFiber1

/--
The native three-component mixed value is definitionally equivalent, under a consistency split,
to a four-consistency-component value plus projection.
-/
theorem value_eq_fourConsistencyValue (ℓ : Labeling) :
    M.value ℓ =
      M.wL * S.αLi * S.leftInterConsistencyValue ℓ +
        M.wL * S.αLf * S.leftFiberConsistencyValue ℓ +
          M.wR * S.αRi * S.rightInterConsistencyValue ℓ +
            M.wR * S.αRf * S.rightFiberConsistencyValue ℓ +
              M.wP * M.projectionValue ℓ := by
  unfold MixedGrassmannUG.value
  rw [S.leftConsistencyValue_eq_inter_fiber_mix ℓ,
    S.rightConsistencyValue_eq_inter_fiber_mix ℓ]
  ring

/--
Four-consistency absorption applied to the native three-component mixed game through a derived
inter/fiber consistency split.
-/
theorem value_le_one_sub_gap_of_projectionTradeoff_splitConsistency
    (ℓ : Labeling)
    {τ Kinter Kfiber χ s : ℝ}
    (hw_sum :
      M.wL * S.αLi + M.wL * S.αLf + M.wR * S.αRi + M.wR * S.αRf + M.wP = 1)
    (hwP0 : 0 ≤ M.wP)
    (hVP_bound :
      M.projectionValue ℓ ≤ τ + (1 - τ) *
        (Kinter * (1 - S.leftInterConsistencyValue ℓ) +
          Kfiber * (1 - S.leftFiberConsistencyValue ℓ) +
            Kinter * (1 - S.rightInterConsistencyValue ℓ) +
              Kfiber * (1 - S.rightFiberConsistencyValue ℓ) + χ + s))
    (habsLi : M.wP * (1 - τ) * Kinter ≤ M.wL * S.αLi)
    (habsLf : M.wP * (1 - τ) * Kfiber ≤ M.wL * S.αLf)
    (habsRi : M.wP * (1 - τ) * Kinter ≤ M.wR * S.αRi)
    (habsRf : M.wP * (1 - τ) * Kfiber ≤ M.wR * S.αRf)
    (hVLi1 : S.leftInterConsistencyValue ℓ ≤ 1)
    (hVLf1 : S.leftFiberConsistencyValue ℓ ≤ 1)
    (hVRi1 : S.rightInterConsistencyValue ℓ ≤ 1)
    (hVRf1 : S.rightFiberConsistencyValue ℓ ≤ 1) :
    M.value ℓ ≤ 1 - M.wP * (1 - τ) * (1 - (χ + s)) := by
  rw [S.value_eq_fourConsistencyValue ℓ]
  exact mixedValue_le_one_sub_gap_of_projectionTradeoff_fourConsistency
    (wLi := M.wL * S.αLi)
    (wLf := M.wL * S.αLf)
    (wRi := M.wR * S.αRi)
    (wRf := M.wR * S.αRf)
    (wP := M.wP)
    (τ := τ)
    (Kinter := Kinter)
    (Kfiber := Kfiber)
    (χ := χ)
    (s := s)
    (VLi := S.leftInterConsistencyValue ℓ)
    (VLf := S.leftFiberConsistencyValue ℓ)
    (VRi := S.rightInterConsistencyValue ℓ)
    (VRf := S.rightFiberConsistencyValue ℓ)
    (VP := M.projectionValue ℓ)
    hw_sum hwP0 hVP_bound habsLi habsLf habsRi habsRf
    hVLi1 hVLf1 hVRi1 hVRf1

end ConsistencySplit

end MixedGrassmannUG

end

end UniqueGames.ConstantRegime
