import Hardness.FourToOne.Inner.Soundness
import Hardness.FourToOne.Inner.FramePairs

/-!
# Shadow moments and the exact-intersection agreement test

The last step of Lemma 6.60 of TR26-179 ("On the Hardness of 4-to-1 Games with Perfect
Completeness"). The shadow moment bound `shadowSampler_moment` lower-bounds the probability that
Alice's row agrees with some petal functional on a sampled pair of row spaces. The row-law
comparison `agreeWindow_ge_rowProb_sub_frame` (immediately after (6.44)) turns this into a lower
bound on `agreeWindow`, the exact-intersection agreement test of §6.7, at the cost of the frame
failure term `(1/2)^(dim W - D)`.

## Main results

* `agreeWindow_ge_shadowMoment`: `agreeWindow ≥ (η²/4)²/384 - (1/2)^(dim W - D)` when every petal
  agrees with probability at least `η` and the number of petals is large enough.
* `shadowMoment_condition39_budget`: the parameter inequalities under `Condition39`.
* `agreeWindow_ge_shadowMoment_of_condition39`: at `Condition39` parameters the agreement is at
  least `exp(-6 q₀⁷)`, the threshold of Lemma 6.60.
-/

namespace Hardness.FourToOne.Inner
open scoped BigOperators Classical
open Games FourToOne.Outer FourToOne.Middle
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℕ}


section Packet
variable {V : Type*} [Fintype V] [LinearOrder V]


/-- The shadow moment bound applied to the exact-intersection agreement test. Assume the sampler
parameters `ShadowSamplerParams`, `0 < ℓ` and `q' ≤ ℓ/10`, and suppose each of the
`M` petal functionals `fs i` agrees with Alice's row with probability at least `η > 0` on its
shadow sampler, and `(1/2)^(h₀ - q') ≤ η²/4` with `h₀ = shadowH0 ℓ`. Then there is a scale
`p > 0` such that, whenever `shadowPetals p ≤ M`,
`(η²/4)²/384 - (1/2)^(dim W - D) ≤ agreeWindow ℓ F pa Q' W`. -/
theorem agreeWindow_ge_shadowMoment {H : Hypergraph3 V} {k t : ℕ}
    (F : AliceTable3 H k t) (pa : AlicePacket3 H k t)
    (cs : ℕ → Fin t) (Es : Fin t → Finset (VertexIndex V k))
    (ℓ s b q' D w M : ℕ) (pre : ℕ → PacketVec V k t)
    (Q Q' W : Submodule (ZMod 2) (PacketVec V k t))
    (Ws : ℕ → Submodule (ZMod 2) (PacketVec V k t))
    (fs : (i : ℕ) → (Ws i →ₗ[ZMod 2] ZMod 2)) (η : ℝ)
    (hpar : ShadowSamplerParams cs Es ℓ s b q' D w M Q Q' W Ws pre)
    (hℓ : 0 < ℓ) (hq' : q' ≤ ℓ/10) (hη : 0 < η)
    (hgen : (1/2 : ℝ) ^ (shadowH0 ℓ - q') ≤ η^2/4)
    (hgood : ∀ i ∈ Finset.range M,
      η ≤ finsetProb (shadowFinset (cs i) Es ℓ s ℓ b Q Q' (Ws i))
        (TableAgrees (alicePacketRow F pa) (fs i))) :
    ∃ p : ℝ, 0 < p ∧ (shadowPetals p ≤ M →
      (η^2/4)^2/384 - (1/2 : ℝ) ^ (Module.finrank (ZMod 2) W - D) ≤
        agreeWindow ℓ F pa Q' W) := by
  obtain ⟨p,hp,hmoment⟩ := shadowSampler_moment cs Es ℓ s b q' D w M pre Q Q' W Ws
    (alicePacketRow F pa) fs η hpar hη hgen hgood
  refine ⟨p,hp,fun hmM => ?_⟩
  have hpair := finsetProb_mono (rowSampleFinset D q' pre W)
    (E := fun r => ∃ i ∈ Finset.range (shadowPetals p),
      shadowLabelEvent cs Es ℓ s b Q Q' Ws (alicePacketRow F pa) fs i r)
    (E' := fun r => TableAgreeOnMeet (alicePacketRow F pa)
      (pairFst ℓ r) (pairSnd (ℓ/10) ℓ r)) (fun r _ h => by
        obtain ⟨i,-,-,h₁,h₂⟩ := h
        exact TableAgreeOnMeet.of_tableAgrees h₁ h₂)
  have hQ'W : Q' ≤ W := by
    rw [← hpar.pre_span,Submodule.span_le]
    rintro _ ⟨j,hj,rfl⟩
    exact hpar.pre_mem_W j hj
  have hrow := agreeWindow_ge_rowProb_sub_frame ℓ q' hℓ hq' F pa Q' W pre
    hpar.pre_span hpar.pre_indep hQ'W
  rw [← hpar.dim_eq] at hrow
  linarith [hmoment hmM]

end Packet

/-- The parameter inequalities for Lemma 6.60 under `Condition39` with `2 ≤ q₀`, for `q' ≤ q₀`
and `2 ℓ₁ ≤ n`: `q' ≤ shadowH0 ℓ₁`; `(1/2)^(shadowH0 ℓ₁ - q') ≤ η²/4` for
`η = exp(-q₀⁶)`; and `exp(-6 q₀⁷) ≤ (η²/4)²/384 - (1/2)^(n - shadowD ℓ₁)`. -/
theorem shadowMoment_condition39_budget {C : ℝ} (P : Condition39 C)
    (n q' : ℕ) (hn : 2*P.ell₁ ≤ n) (hq' : q' ≤ P.q₀) (hq2 : 2 ≤ P.q₀) :
    q' ≤ shadowH0 P.ell₁ ∧
    (1/2 : ℝ)^(shadowH0 P.ell₁ - q') ≤ Real.exp (-((P.q₀ : ℝ)^6))^2/4 ∧
    Real.exp (-6*(P.q₀ : ℝ)^7) ≤
      (Real.exp (-((P.q₀ : ℝ)^6))^2/4)^2/384 -
        (1/2 : ℝ)^(n-shadowD P.ell₁) := by
  have hqR : (2 : ℝ) ≤ (P.q₀ : ℝ) := by exact_mod_cast hq2
  have hq1 : (1 : ℝ) ≤ (P.q₀ : ℝ) := by linarith
  have hq7 : (1 : ℝ) ≤ (P.q₀ : ℝ)^7 := one_le_pow₀ hq1
  have hq6 : (P.q₀ : ℝ)^6 ≤ (P.q₀ : ℝ)^7 :=
    pow_le_pow_right₀ hq1 (by norm_num)
  have hq : (P.q₀ : ℝ) ≤ (P.q₀ : ℝ)^7 := le_self_pow₀ hq1 (by norm_num)
  have hq'R : (q' : ℝ) ≤ (P.q₀ : ℝ) := by exact_mod_cast hq'
  have hell := Params67.mul_q₀_pow_seven_le_ell₁ P
  have hhN : P.ell₁ ≤ 10*(P.ell₁/10)+9 := by omega
  have hh : (P.ell₁ : ℝ) ≤ 10*((P.ell₁/10 : ℕ) : ℝ)+9 := by exact_mod_cast hhN
  have hq'h : q' ≤ shadowH0 P.ell₁ := by
    unfold shadowH0
    have hr : (q' : ℝ) ≤ ((P.ell₁/10 : ℕ) : ℝ) := by linarith
    exact_mod_cast hr
  have hexp : (12288 : ℝ) ≤ Real.exp 14 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h2 14
    rw [← Real.exp_nat_mul] at hh
    norm_num at hh
    linarith
  have hsmall {x y : ℝ} (hxy : y+14 ≤ x) :
      Real.exp (-x) ≤ Real.exp (-y)/12288 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 12288)]
    calc
      _ ≤ Real.exp (-x) * Real.exp 14 :=
        mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le
      _ = Real.exp (-x+14) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have hframeN : shadowH0 P.ell₁ ≤ n-shadowD P.ell₁ := by
    unfold shadowD shadowH0
    omega
  have hframeR : ((shadowH0 P.ell₁ : ℕ) : ℝ) ≤ ((n-shadowD P.ell₁ : ℕ) : ℝ) := by
    exact_mod_cast hframeN
  have hframe : (1/2 : ℝ)^(n-shadowD P.ell₁) ≤ Real.exp (-4*(P.q₀ : ℝ)^6)/12288 := by
    refine (half_pow_le_exp_neg_half _).trans ?_
    have hx : 4*(P.q₀ : ℝ)^6+14 ≤ ((n-shadowD P.ell₁ : ℕ) : ℝ)/2 := by
      unfold shadowH0 at hframeR
      linarith
    simpa only [neg_div,neg_mul] using hsmall hx
  have htarget : Real.exp (-6*(P.q₀ : ℝ)^7) ≤ Real.exp (-4*(P.q₀ : ℝ)^6)/12288 := by
    have hq6low : (64 : ℝ) ≤ (P.q₀ : ℝ)^6 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hqR 6)
    have hq76 : 2*(P.q₀ : ℝ)^6 ≤ (P.q₀ : ℝ)^7 := by
      nlinarith [mul_nonneg (show 0 ≤ (P.q₀ : ℝ)-2 by linarith)
        (pow_nonneg (show 0 ≤ (P.q₀ : ℝ) by positivity) 6)]
    have hx : 4*(P.q₀ : ℝ)^6+14 ≤ 6*(P.q₀ : ℝ)^7 := by linarith
    simpa only [neg_div,neg_mul] using hsmall hx
  refine ⟨hq'h,?_,?_⟩
  · have he : (shadowH0 P.ell₁ - q' : ℕ) + q' = shadowH0 P.ell₁ :=
      Nat.sub_add_cancel hq'h
    have heR : ((shadowH0 P.ell₁ - q' : ℕ) : ℝ) + (q' : ℝ) =
        ((shadowH0 P.ell₁ : ℕ) : ℝ) := by exact_mod_cast he
    have hsmall' := half_pow_le_exp_neg_half (shadowH0 P.ell₁-q')
    have hx : 2*(P.q₀ : ℝ)^6+14 ≤ ((shadowH0 P.ell₁-q' : ℕ) : ℝ)/2 := by
      unfold shadowH0 at heR ⊢
      linarith
    have hsm : Real.exp (-((shadowH0 P.ell₁-q' : ℕ) : ℝ)/2) ≤
        Real.exp (-2*(P.q₀ : ℝ)^6)/12288 := by
      simpa only [neg_div,neg_mul] using hsmall hx
    have hpos : 0 ≤ Real.exp (-2*(P.q₀ : ℝ)^6) := (Real.exp_pos _).le
    have heq : Real.exp (-((P.q₀ : ℝ)^6))^2 = Real.exp (-2*(P.q₀ : ℝ)^6) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [heq]
    calc
      _ ≤ Real.exp (-2*(P.q₀ : ℝ)^6)/12288 := hsmall'.trans hsm
      _ ≤ _ := by linarith
  · have heq : (Real.exp (-((P.q₀ : ℝ)^6))^2/4)^2/384 =
        Real.exp (-4*(P.q₀ : ℝ)^6)/6144 := by
      calc
        _ = Real.exp (-((P.q₀ : ℝ)^6))^4/6144 := by ring
        _ = _ := by
          congr 1
          rw [← Real.exp_nat_mul]
          congr 1
          ring
    rw [heq]
    linarith

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- At `Condition39` parameters with `2 ≤ q₀`, `q' ≤ q₀` and `2 ℓ₁ ≤ dim W`: if each of the `M`
petals agrees with Alice's row with probability at least `exp(-q₀⁶)`, then there is a scale
`p > 0` such that `shadowPetals p ≤ M` implies `exp(-6 q₀⁷) ≤ agreeWindow ℓ₁ F pa Q' W`, the
test threshold of Lemma 6.60. -/
theorem agreeWindow_ge_shadowMoment_of_condition39 {C : ℝ} (P : Condition39 C)
    {H : Hypergraph3 V} (F : AliceTable3 H P.k P.t) (pa : AlicePacket3 H P.k P.t)
    (hq2 : 2 ≤ P.q₀) (cs : ℕ → Fin P.t) (Es : Fin P.t → Finset (VertexIndex V P.k))
    (b q' D w M : ℕ) (pre : ℕ → PacketVec V P.k P.t)
    (Q Q' W : Submodule (ZMod 2) (PacketVec V P.k P.t))
    (Ws : ℕ → Submodule (ZMod 2) (PacketVec V P.k P.t))
    (fs : (i : ℕ) → (Ws i →ₗ[ZMod 2] ZMod 2))
    (hpar : ShadowSamplerParams cs Es P.ell₁ P.s b q' D w M Q Q' W Ws pre)
    (hq' : q' ≤ P.q₀) (hWdim : 2*P.ell₁ ≤ Module.finrank (ZMod 2) W)
    (hgood : ∀ i ∈ Finset.range M,
      Real.exp (-((P.q₀ : ℝ)^6)) ≤
        finsetProb (shadowFinset (cs i) Es P.ell₁ P.s P.ell₁ b Q Q' (Ws i))
          (TableAgrees (alicePacketRow F pa) (fs i))) :
    ∃ p : ℝ, 0 < p ∧ (shadowPetals p ≤ M →
      Real.exp (-6*(P.q₀ : ℝ)^7) ≤ agreeWindow P.ell₁ F pa Q' W) := by
  obtain ⟨hq'h,hgen,hnum⟩ := shadowMoment_condition39_budget P
    (Module.finrank (ZMod 2) W) q' hWdim hq' hq2
  obtain ⟨p,hp,hmoment⟩ := agreeWindow_ge_shadowMoment F pa cs Es P.ell₁ P.s b q' D w M
    pre Q Q' W Ws fs (Real.exp (-((P.q₀ : ℝ)^6))) hpar P.ell₁_pos hq'h
    (Real.exp_pos _) hgen hgood
  rw [← hpar.dim_eq] at hnum
  exact ⟨p,hp,fun hM => hnum.trans (hmoment hM)⟩


end
end Hardness.FourToOne.Inner
