import Grassmann.Graph.ZoomWindow
import Hardness.FourToOne.Middle.Soundness
import Hardness.FourToOne.Inner.Soundness
import Hardness.FourToOne.Prelim.FlagAgreement

open scoped BigOperators Classical

open Games Probability Grassmann Boolean Hardness.FourToOne.Outer Hardness.FourToOne.Middle

set_option synthInstance.maxSize 4000

/-!
# Raw advice window and extension counts

These lemmas count prefix-conditioned advice flags in the 4-to-1 inner
verifier. The extension bound retains the joint law of the raw images.
-/

namespace Hardness.FourToOne.Inner.RawWindows

theorem repair_dInPlus_hiddenPrefix_factorization {V : Type*} [Fintype V] [LinearOrder V]
    (H : Hypergraph3 V) (k ℓ₁ ℓ₂ t s q₀ : ℕ)
    (hq₀ : q₀ ≤ 2 * ℓ₁) (hq₀ℓ : q₀ ≤ ℓ₁) (hℓ₁ : 1 ≤ ℓ₁) (β : NNReal) (hβ : β ≤ 1) [NeZero t]
    [Nonempty (EdgeChoice H k)] :
    HiddenPrefixIndep (dInPlus H k ℓ₁ ℓ₂ t s q₀ hq₀ hℓ₁ β hβ) := by
  classical
  let U := lowSpace (by omega : ℓ₁ ≤ 2 * ℓ₁)
  let S := lowSpace hq₀
  let Vp := lowSpace (by omega : ℓ₁ + 1 ≤ 2 * ℓ₁)
  have hSU : S ≤ U := lowSpace_mono hq₀ℓ _ _
  have hUV : U ≤ Vp := lowSpace_mono (by omega) _ _
  letI : Fintype U := Fintype.ofFinite U
  haveI : Finite (U ≃ₗ[ZMod 2] U) :=
    Finite.of_injective LinearEquiv.toEquiv LinearEquiv.toEquiv_injective
  letI : Fintype (U ≃ₗ[ZMod 2] U) := Fintype.ofFinite _
  have hraw (c : Fin t) (Es : Fin t → Finset (VertexIndex V k))
      (L K Q : Submodule (ZMod 2) (PacketVec V k t))
      (t0 : U →ₗ[ZMod 2] PacketVec V k t) (ht0 : LinearMap.range t0 = L) :
      finsetProb (adviceFinset (ℓ := 2 * ℓ₁) (q := advLength (2 * ℓ₁) s) (critOne c) Es)
        (fun A => Mspan (critOne c) s A U = L ∧
          Mspan (critOne c) s A Vp = K ∧ Mspan (critOne c) s A S = Q)
        = finsetProb (adviceFinset (ℓ := 2 * ℓ₁) (q := advLength (2 * ℓ₁) s) (critOne c) Es)
            (fun A => Mspan (critOne c) s A U = L ∧ Mspan (critOne c) s A Vp = K)
          * finsetProb Finset.univ (fun h : U ≃ₗ[ZMod 2] U =>
            (S.comap U.subtype).map (t0.comp h.toLinearMap) = Q) := by
    have hc := card_advice_prefix_joint (s := s) (critOne c) Es S U Vp hSU hUV L K Q t0 ht0
    have hcR := congrArg (fun n : ℕ => (n : ℝ)) hc
    simp only [Nat.cast_mul] at hcR
    have ha : ((adviceFinset (ι := VertexIndex V k) (ℓ := 2 * ℓ₁)
        (q := advLength (2 * ℓ₁) s) (critOne c) Es).card : ℝ) ≠ 0 := by
      exact_mod_cast (Finset.card_ne_zero.mpr (adviceFinset_nonempty _ _))
    have hg : (Fintype.card (U ≃ₗ[ZMod 2] U) : ℝ) ≠ 0 := by
      exact_mod_cast (Fintype.card_ne_zero : Fintype.card (U ≃ₗ[ZMod 2] U) ≠ 0)
    simp only [finsetProb_eq_card_div, Finset.card_univ]
    field_simp
    exact hcR
  intro y x Qst
  let kernel : ℝ := if hr : ∃ f : U →ₗ[ZMod 2] PacketVec V k t,
      LinearMap.range f = y.2.2 then
    finsetProb Finset.univ (fun h : U ≃ₗ[ZMod 2] U =>
      (S.comap U.subtype).map (hr.choose.comp h.toLinearMap) = Qst) else 0
  have hrawAll (c : Fin t) (Es : Fin t → Finset (VertexIndex V k))
      (K : Submodule (ZMod 2) (PacketVec V k t)) :
      finsetProb (adviceFinset (ℓ := 2 * ℓ₁) (q := advLength (2 * ℓ₁) s) (critOne c) Es)
        (fun A => Mspan (critOne c) s A U = y.2.2 ∧
          Mspan (critOne c) s A Vp = K ∧ Mspan (critOne c) s A S = Qst)
        = finsetProb (adviceFinset (ℓ := 2 * ℓ₁) (q := advLength (2 * ℓ₁) s) (critOne c) Es)
            (fun A => Mspan (critOne c) s A U = y.2.2 ∧ Mspan (critOne c) s A Vp = K)
          * kernel := by
    by_cases hr : ∃ f : U →ₗ[ZMod 2] PacketVec V k t, LinearMap.range f = y.2.2
    · simp only [kernel, dif_pos hr]
      exact hraw c Es y.2.2 K Qst hr.choose hr.choose_spec
    · have hmiss (A : MixedAdvice (VertexIndex V k) t (2 * ℓ₁) (advLength (2 * ℓ₁) s)) :
          Mspan (critOne c) s A U ≠ y.2.2 := by
        intro hA
        apply hr
        refine ⟨(mvecLin (critOne c) s A).domRestrict U, ?_⟩
        rw [LinearMap.range_domRestrict]
        exact hA
      simp [finsetProb_eq_card_div, hmiss, kernel, hr]
  have hsigma (c : Fin t) (p : ℕ) (hp : p ≤ 2 * ℓ₁)
      (A : MixedAdvice (VertexIndex V k) t (2 * ℓ₁) (advLength (2 * ℓ₁) s)) :
      sigmaSub c ℓ₁ s p hp A = Mspan (critOne c) s A (lowSpace hp) := by
    rw [sigmaSub, Mspan_lowSpace (critOne c) s hp (advLength_sub_le hp) le_rfl]
  have hpair (x' : BobQ3 V k t) :
      dinProb (dInPlus H k ℓ₁ ℓ₂ t s q₀ hq₀ hℓ₁ β hβ)
          (fun z => (z.1, z.2.2) = (y, x') ∧ z.2.1 = Qst)
        = dinProb (dInPlus H k ℓ₁ ℓ₂ t s q₀ hq₀ hℓ₁ β hβ)
          (fun z => (z.1, z.2.2) = (y, x')) * kernel := by
    simp only [dInPlus, dinProb_bind, dinProb_map]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun Es _ => ?_
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [mul_assoc]
    congr 1
    simp only [dinProb, uniformAdvice, prob_uniformOnFinset, Prod.ext_iff, hsigma]
    by_cases houter : Es = y.1 ∧ w.2.1 = y.2.1 ∧
        w.2.2.1 = x'.1 ∧ w.2.2.2 = x'.2.1
    · have h1 := houter.1
      have h2 := houter.2.1
      have h3 := houter.2.2.1
      have h4 := houter.2.2.2
      simp only [h1, h2, h3, h4, true_and, and_true]
      convert hrawAll w.1 w.2.2.1 x'.2.2 using 1 <;>
        simp [h3, Hardness.FourToOne.finsetProb, finsetProb, U, S, Vp,
          and_assoc, and_left_comm, and_comm]
      left
      congr 1
      congr 1
      congr 1
      ext A
      simp only [Finset.mem_filter]
    · have hfalse (A : MixedAdvice (VertexIndex V k) t (2 * ℓ₁) (advLength (2 * ℓ₁) s)) :
          ¬ ((Es = y.1 ∧ w.2.1 = y.2.1 ∧
              Mspan (critOne w.1) s A U = y.2.2) ∧
            w.2.2.1 = x'.1 ∧ w.2.2.2 = x'.2.1 ∧
              Mspan (critOne w.1) s A Vp = x'.2.2) := by
        tauto
      simp [Hardness.FourToOne.finsetProb, hfalse, U, Vp] at *
  let μ := dInPlus H k ℓ₁ ℓ₂ t s q₀ hq₀ hℓ₁ β hβ
  have hYQ : dinProb μ (fun z => z.1 = y ∧ z.2.1 = Qst)
      = dinProb μ (fun z => z.1 = y) * kernel := by
    calc
      _ = ∑ b : BobQ3 V k t,
          dinProb μ (fun z => (z.1, z.2.2) = (y, b) ∧ z.2.1 = Qst) := by
        rw [← dinProb_fiberwise μ (fun z => z.1 = y ∧ z.2.1 = Qst) (fun z => z.2.2)]
        refine Finset.sum_congr rfl fun b _ => ?_
        apply dinProb_congr
        intro z
        simp only [Prod.ext_iff]
        tauto
      _ = ∑ b : BobQ3 V k t,
          dinProb μ (fun z => (z.1, z.2.2) = (y, b)) * kernel := by
        exact Finset.sum_congr rfl fun b _ => hpair b
      _ = _ := by
        rw [← Finset.sum_mul]
        congr 1
        rw [← dinProb_fiberwise μ (fun z => z.1 = y) (fun z => z.2.2)]
        refine Finset.sum_congr rfl fun b _ => ?_
        apply dinProb_congr
        intro z
        simp only [Prod.ext_iff]
  rw [hpair x]
  by_cases hy : dinProb μ (fun z => z.1 = y) = 0
  · have hp : dinProb μ (fun z => (z.1, z.2.2) = (y, x)) = 0 := by
      apply le_antisymm
      · rw [← hy]
        refine dinProb_mono μ fun z hz => ?_
        exact (Prod.mk.inj hz).1
      · exact dinProb_nonneg _ _
    change dinProb μ (fun z => (z.1, z.2.2) = (y, x)) * kernel = _
    rw [hp]
    simp
  · have hk : dinCond μ (fun z => z.1 = y) (fun z => z.2.1 = Qst) = kernel := by
      unfold dinCond
      rw [hYQ, mul_div_cancel_left₀ _ hy]
    change dinProb μ (fun z => (z.1, z.2.2) = (y, x)) * kernel =
      dinProb μ (fun z => (z.1, z.2.2) = (y, x)) *
        dinCond μ (fun z => z.1 = y) (fun z => z.2.1 = Qst)
    rw [hk]

theorem sameTable_hiddenPrefix_step {V : Type*} [Fintype V] [LinearOrder V]
    {H : Hypergraph3 V} {k t : ℕ} (μ : FDist (DinSample H k t))
    (F : AliceTable3 H k t) (G : BobTable3 V k t) {η : ℝ}
    (hfact : HiddenPrefixIndep μ) (htr : Transferable3 μ F G η)
    (f : PacketVec V k t →ₗ[ZMod 2] ZMod 2) (C : AliceQ3 H k t → Prop)
    (Qst : Submodule (ZMod 2) (PacketVec V k t)) :
    η * dinCond μ (fun z => C z.1 ∧ z.2.1 = Qst) (fun z => AliceQAgrees F f z.1)
      ≤ dinCond μ (fun z => C z.1 ∧ z.2.1 = Qst)
          (fun z => BobRestrAgrees G z.2.2 z.1.2.2 f) := by
  classical
  have htrA : ∀ y : AliceQ3 H k t, (C y ∧ AliceQAgrees F f y) →
      η * dinProb μ (fun z => z.1 = y)
        ≤ dinProb μ (fun z => z.1 = y ∧ Vrf3Event F G z) := by
    intro y hy
    exact ProbAux.mul_prob_le_of_le_cond μ (htr.1 y hy.2.ne_none)
  have hstep := mul_dinProb_le_of_hiddenKernel
    (hiddenKernelFactors_of_hiddenPrefixIndep hfact)
    (fun z z' hzz => vrf3Event_congr_questions F G hzz)
    (fun y => C y ∧ AliceQAgrees F f y) (η := η) Qst htrA
  have hnum : η * dinProb μ (fun z => (C z.1 ∧ z.2.1 = Qst) ∧ AliceQAgrees F f z.1)
      ≤ dinProb μ (fun z => (C z.1 ∧ z.2.1 = Qst) ∧ BobRestrAgrees G z.2.2 z.1.2.2 f) := by
    have e1 : dinProb μ (fun z => (C z.1 ∧ z.2.1 = Qst) ∧ AliceQAgrees F f z.1)
        = dinProb μ (fun z => (C z.1 ∧ AliceQAgrees F f z.1) ∧ z.2.1 = Qst) :=
      dinProb_congr μ fun z => by tauto
    rw [e1]
    refine le_trans hstep (dinProb_mono μ ?_)
    rintro z ⟨⟨hC, hag⟩, hQ, hv⟩
    exact ⟨⟨hC, hQ⟩, bobRestrAgrees_of_vrf3Event hv hag⟩
  unfold dinCond
  rw [mul_div_assoc']
  exact div_le_div_of_nonneg_right hnum (dinProb_nonneg _ _)

theorem raw_window_mass_ge {V : Type*} [Fintype V] [LinearOrder V]
    {C : ℝ} (P : Condition39 C) {H : Hypergraph3 V}
    {μ : FDist (DinSample H P.k P.t)} {p : AlicePacket3 H P.k P.t}
    {Q W : Submodule (ZMod 2) (PacketVec V P.k P.t)}
    (hsm : WindowMass P.ell₁ μ p Q) (hQW : Q ≤ W) (hWle : W ≤ alicePacketSpace p)
    {F : AliceTable3 H P.k P.t} (hans : AnswerableAlice P.ell₁ P.q₀ F p Q)
    (hqell : P.q₀ + 1 ≤ P.ell₁) (hcodimRel : relCodim (alicePacketSpace p) W = P.q₀) :
    (2 : ℝ) ^ (-((P.ell₁ : ℝ) ^ 2))
      ≤ dinCond μ (fun z => alicePacket3 z.1 = p ∧ z.2.1 = Q) (fun z => z.1.2.2 ≤ W) := by
  obtain ⟨hQdim, W0, hW0le, _, hcodim0, f0, hagree0⟩ := hans
  have hell0 : P.ell₁ ≤ Module.finrank (ZMod 2) W0 :=
    le_finrank_of_zoomProb_pos (lt_of_lt_of_le (Real.exp_pos _) hagree0)
  have hWdim := Submodule.finrank_mono hWle
  have hW0dim := Submodule.finrank_mono hW0le
  have hcodim : Module.finrank (ZMod 2) W + P.q₀ =
      Module.finrank (ZMod 2) (alicePacketSpace p) := by
    change Module.finrank (ZMod 2) (alicePacketSpace p) -
      Module.finrank (ZMod 2) W = P.q₀ at hcodimRel
    omega
  have hellW : P.ell₁ ≤ Module.finrank (ZMod 2) W := by
    change Module.finrank (ZMod 2) (alicePacketSpace p) -
      Module.finrank (ZMod 2) W0 = P.q₀ at hcodim0
    omega
  have hnat : P.q₀ * (P.ell₁ - P.q₀ + 1) + 1 ≤ P.ell₁ * P.ell₁ := by
    have h1 : P.q₀ ≤ P.ell₁ - 1 := by omega
    have h2 : P.ell₁ - P.q₀ + 1 ≤ P.ell₁ + 1 := by omega
    have hm := Nat.mul_le_mul h1 h2
    have hs : P.ell₁ - 1 + 1 = P.ell₁ := by omega
    nlinarith
  have hcast : ((P.q₀ * (P.ell₁ - P.q₀ + 1) : ℕ) : ℝ) + 1
      ≤ (P.ell₁ : ℝ) * (P.ell₁ : ℝ) := by exact_mod_cast hnat
  have hcount : 2 * (2 : ℝ) ^ (-((P.ell₁ : ℝ) ^ 2))
      ≤ zoomProb P.ell₁ Q (alicePacketSpace p)
          (fun L => (L : Submodule (ZMod 2) (PacketVec V P.k P.t)) ≤ W) := by
    refine le_trans ?_ (two_pow_inv_le_zoomProb_le_window hQW hWle hQdim
      (by omega) hellW hcodim)
    rw [show ((2 : ℝ) ^ (P.q₀ * (P.ell₁ - P.q₀ + 1)))⁻¹
        = (2 : ℝ) ^ (-((P.q₀ * (P.ell₁ - P.q₀ + 1) : ℕ) : ℝ)) by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]]
    calc
      _ = (2 : ℝ) ^ (1 - (P.ell₁ : ℝ) ^ 2) := by
        rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  have hfour : (4 : ℝ) ^ (-((P.ell₁ : ℝ) ^ 2))
      ≤ (2 : ℝ) ^ (-((P.ell₁ : ℝ) ^ 2)) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) (by norm_num) (neg_nonpos.mpr (sq_nonneg _))
  have heps := Params67.t_rpow_le_half_four_rpow P
  have hsm' := hsm.le_dinCond (fun L => L ≤ W)
  have hpow : 0 ≤ (2 : ℝ) ^ (-((P.ell₁ : ℝ) ^ 2)) := by positivity
  linarith

/-- Paper (6.16): disintegrate a conditional event over Bob packets, keeping
all of the original conditioning, then threshold the fiber agreement. -/
theorem dinCond_good_fiber_ge {Ω β : Type*} [Fintype Ω] [Fintype β]
    (μ : FDist Ω) (C E : Ω → Prop) (b : Ω → β) {a : ℝ}
    (ha : 0 ≤ a) (hC : 0 < dinProb μ C) (hstep : a ≤ dinCond μ C E) :
    a / 2 ≤ dinCond μ C (fun z =>
      a / 2 ≤ dinCond μ (fun z' => C z' ∧ b z' = b z) E) := by
  classical
  let good : β → Prop := fun x => a / 2 ≤ dinCond μ (fun z => C z ∧ b z = x) E
  have hsum : dinCond μ C E = ∑ x, dinCond μ C (fun z => b z = x)
      * dinCond μ (fun z => C z ∧ b z = x) E := by
    simp only [← dinCond_chain]
    unfold dinCond
    rw [← Finset.sum_div]
    congr 1
    rw [← dinProb_fiberwise μ (fun z => C z ∧ E z) b]
    refine Finset.sum_congr rfl fun x _ => dinProb_congr μ ?_
    intro z
    tauto
  have hterm : ∀ x, dinCond μ C (fun z => b z = x)
      * dinCond μ (fun z => C z ∧ b z = x) E
      ≤ (if good x then dinCond μ C (fun z => b z = x) else 0)
        + (a / 2) * dinCond μ C (fun z => b z = x) := by
    intro x
    have hw := dinCond_nonneg μ C (fun z => b z = x)
    have hv := dinCond_le_one μ (fun z => C z ∧ b z = x) E
    by_cases hg : good x
    · rw [ite_eq_left hg]
      nlinarith
    · rw [ite_eq_right hg]
      have hv' : dinCond μ (fun z => C z ∧ b z = x) E ≤ a / 2 := (not_le.mp hg).le
      nlinarith
  have hb := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => hterm x)
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.mul_sum,
    sum_dinCond_fiberwise μ C b hC, mul_one,
    sum_dinCond_fiberwise_filter μ C b good] at hb
  rw [← hsum] at hb
  exact (show a / 2 ≤ dinCond μ C (fun z => good (b z)) by linarith)

/-- Paper (6.17): the good Bob packets retain at least `4^(-ell₁²)` mass
at the fixed Alice packet and prefix. Step3 must turn each such packet into
PreAnswerableBob using this same retained conditional law. -/
theorem good_bob_packet_mass_ge {V : Type*} [Fintype V] [LinearOrder V]
    {C : ℝ} (P : Condition39 C) {H : Hypergraph3 V}
    {μ : FDist (DinSample H P.k P.t)} {p : AlicePacket3 H P.k P.t}
    {Q W : Submodule (ZMod 2) (PacketVec V P.k P.t)}
    {F : AliceTable3 H P.k P.t} (G : BobTable3 V P.k P.t)
    (f : PacketVec V P.k P.t →ₗ[ZMod 2] ZMod 2)
    (hsm : WindowMass P.ell₁ μ p Q) (hans : AnswerableAlice P.ell₁ P.q₀ F p Q)
    (hQW : Q ≤ W) (hWle : W ≤ alicePacketSpace p)
    (hqell : P.q₀ + 1 ≤ P.ell₁) (hcodim : relCodim (alicePacketSpace p) W = P.q₀)
    (hstep : 0 < dinCond μ (fun z => alicePacket3 z.1 = p ∧ z.2.1 = Q)
        (fun z => z.1.2.2 ≤ W) →
      Real.exp (-3 * (P.q₀ : ℝ) ^ 3)
        ≤ dinCond μ (fun z => (alicePacket3 z.1 = p ∧ z.1.2.2 ≤ W) ∧ z.2.1 = Q)
          (fun z => BobRestrAgrees G z.2.2 z.1.2.2 f)) :
    (4 : ℝ) ^ (-((P.ell₁ : ℝ) ^ 2))
      ≤ dinCond μ (fun z => alicePacket3 z.1 = p ∧ z.2.1 = Q)
        (fun z => Real.exp (-3 * (P.q₀ : ℝ) ^ 3) / 2
          ≤ dinCond μ (fun z' =>
              ((alicePacket3 z'.1 = p ∧ z'.2.1 = Q) ∧ z'.1.2.2 ≤ W)
                ∧ bobPacket3 z'.2.2 = bobPacket3 z.2.2)
            (fun z' => BobRestrAgrees G z'.2.2 z'.1.2.2 f)) := by
  classical
  let D : DinSample H P.k P.t → Prop := fun z => alicePacket3 z.1 = p ∧ z.2.1 = Q
  let B : DinSample H P.k P.t → Prop := fun z => z.1.2.2 ≤ W
  let E : DinSample H P.k P.t → Prop := fun z => BobRestrAgrees G z.2.2 z.1.2.2 f
  let a : ℝ := Real.exp (-3 * (P.q₀ : ℝ) ^ 3)
  let good : DinSample H P.k P.t → Prop := fun z => a / 2 ≤
    dinCond μ (fun z' => (D z' ∧ B z') ∧ bobPacket3 z'.2.2 = bobPacket3 z.2.2) E
  have hwin : (2 : ℝ) ^ (-((P.ell₁ : ℝ) ^ 2)) ≤ dinCond μ D B :=
    raw_window_mass_ge P hsm hQW hWle hans hqell hcodim
  have hwinpos : 0 < dinCond μ D B :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hwin
  have hC : 0 < dinProb μ (fun z => D z ∧ B z) := by
    by_contra h
    have hz : dinProb μ (fun z => D z ∧ B z) = 0 :=
      le_antisymm (not_lt.mp h) (dinProb_nonneg _ _)
    have hzcond : dinCond μ D B = 0 := by simp [dinCond, hz]
    rw [hzcond] at hwinpos
    exact lt_irrefl _ hwinpos
  have hstep' : a ≤ dinCond μ (fun z => D z ∧ B z) E := by
    have hs := hstep hwinpos
    have hc : dinCond μ (fun z => (alicePacket3 z.1 = p ∧ z.1.2.2 ≤ W) ∧ z.2.1 = Q) E
        = dinCond μ (fun z => D z ∧ B z) E :=
      dinCond_congr_cond μ fun z => by dsimp [D, B]; tauto
    exact hs.trans_eq hc
  have hgood : a / 2 ≤ dinCond μ (fun z => D z ∧ B z) good :=
    dinCond_good_fiber_ge μ (fun z => D z ∧ B z) E (fun z => bobPacket3 z.2.2)
      (Real.exp_nonneg _) hC hstep'
  have hmass : (2 : ℝ) ^ (-((P.ell₁ : ℝ) ^ 2)) * (a / 2) ≤ dinCond μ D good := by
    calc
      _ ≤ dinCond μ D B * dinCond μ (fun z => D z ∧ B z) good :=
        mul_le_mul hwin hgood (by dsimp [a]; positivity) (dinCond_nonneg _ _ _)
      _ = dinCond μ D (fun z => B z ∧ good z) := (dinCond_chain μ D B good).symm
      _ ≤ dinCond μ D good := dinCond_mono μ D fun _ h => h.2
  have hq1 : (1 : ℝ) ≤ (P.q₀ : ℝ) := by exact_mod_cast P.q₀_pos
  have hq37 : (P.q₀ : ℝ) ^ 3 ≤ (P.q₀ : ℝ) ^ 7 :=
    pow_le_pow_right₀ hq1 (by norm_num)
  have hq7 : (1 : ℝ) ≤ (P.q₀ : ℝ) ^ 7 := one_le_pow₀ hq1
  have hl := Params67.mul_q₀_pow_seven_le_ell₁ P
  have hl1 : (1600 : ℝ) ≤ (P.ell₁ : ℝ) := by nlinarith
  have hlsq : (1600 : ℝ) * (P.ell₁ : ℝ) ≤ (P.ell₁ : ℝ) ^ 2 := by nlinarith
  have hloglo : (0.6931471803 : ℝ) ≤ Real.log 2 := Real.log_two_gt_d9.le
  have hloghi : Real.log 2 ≤ (0.6931471808 : ℝ) := Real.log_two_lt_d9.le
  have hkey : -2 * Real.log 2 * (P.ell₁ : ℝ) ^ 2
      ≤ -Real.log 2 * (P.ell₁ : ℝ) ^ 2 - 3 * (P.q₀ : ℝ) ^ 3 - Real.log 2 := by
    nlinarith
  have harith : (4 : ℝ) ^ (-((P.ell₁ : ℝ) ^ 2))
      ≤ (2 : ℝ) ^ (-((P.ell₁ : ℝ) ^ 2)) * (a / 2) := by
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      ring
    have hhalf : (2 : ℝ)⁻¹ = Real.exp (-Real.log 2) := by
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    dsimp [a]
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4),
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), hlog4,
      div_eq_mul_inv, hhalf, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [hkey]
  exact harith.trans hmass

/-- Proposition6.20 averaged over middle prefixes with any retained prefix
 guard: the conditional chance that the next level stays in W is 2^(-w),
 up to 2^(-s). This is the full/middle window ratio required in Step3. -/
theorem abs_raw_window_succ_cond_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {t ell s w : ℕ} (hell : 0 < ell)
    (J : Finset (Fin t)) (Es : Fin t → Finset ι)
    (W : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) (hW : W ≤ packetSpace Es)
    (hcodim : Module.finrank (ZMod 2) W + w = Module.finrank (ZMod 2) (packetSpace Es))
    (Guard : MixedAdvice ι t (ell - 1) (advLength (ell - 1) (2 ^ (ell - (ell - 1)) * s)) → Prop)
    (hcond : ((adviceFinset (q := advLength ell s) J Es).filter fun A =>
      Guard (subAdvice (Nat.sub_le ell 1) (advLength_sub_le (Nat.sub_le ell 1)) A) ∧
      sigmaAdv J (2 ^ (ell - (ell - 1)) * s)
        (subAdvice (Nat.sub_le ell 1) (advLength_sub_le (Nat.sub_le ell 1)) A) ≤ W).Nonempty) :
    |condProb (adviceFinset (q := advLength ell s) J Es)
        (fun A => Guard (subAdvice (Nat.sub_le ell 1) (advLength_sub_le (Nat.sub_le ell 1)) A) ∧
          sigmaAdv J (2 ^ (ell - (ell - 1)) * s)
            (subAdvice (Nat.sub_le ell 1) (advLength_sub_le (Nat.sub_le ell 1)) A) ≤ W)
        (fun A => sigmaAdv J s A ≤ W) - (1 / 2 : ℝ) ^ w| ≤ (1 / 2 : ℝ) ^ s := by
  classical
  let mid := fun A : MixedAdvice ι t ell (advLength ell s) =>
    subAdvice (Nat.sub_le ell 1) (advLength_sub_le (Nat.sub_le ell 1)) A
  let T := (adviceFinset (q := advLength ell s) J Es).filter fun A =>
    Guard (mid A) ∧ sigmaAdv J (2 ^ (ell - (ell - 1)) * s) (mid A) ≤ W
  let Ev := fun A : MixedAdvice ι t ell (advLength ell s) => sigmaAdv J s A ≤ W
  have hfiber : ∀ b ∈ T.image mid,
      |finsetProb (T.filter fun A => mid A = b) Ev - (1 / 2 : ℝ) ^ w|
        ≤ (1 / 2 : ℝ) ^ s := by
    intro b hb
    obtain ⟨A, hA, hAb⟩ := Finset.mem_image.mp hb
    obtain ⟨hAlegal, hGuard, hmidW⟩ := Finset.mem_filter.mp hA
    have hbGuard : Guard b := hAb ▸ hGuard
    have hbW : sigmaAdv J (2 ^ (ell - (ell - 1)) * s) b ≤ W := hAb ▸ hmidW
    have hbLegal : IsAdvice J Es b := hAb ▸
      isAdvice_subAdvice (Nat.sub_le ell 1) (advLength_sub_le (Nat.sub_le ell 1))
        (mem_adviceFinset.mp hAlegal)
    have hf : T.filter (fun A => mid A = b)
        = (adviceFinset (q := advLength ell s) J Es).filter (fun A => mid A = b) := by
      ext A
      simp only [T, Finset.mem_filter]
      constructor
      · exact fun h => ⟨h.1.1, h.2⟩
      · rintro ⟨hA, hmid⟩
        refine ⟨⟨hA, ?_, ?_⟩, hmid⟩
        · rw [hmid]
          exact hbGuard
        · rw [hmid]
          exact hbW
    rw [hf, ← condProb_eq_finsetProb]
    exact abs_condProb_sigmaAdv_le_sub_le hell J Es W hW hcodim b hbLegal hbW
  have hTne : T.Nonempty := hcond
  have hone : finsetProb T (fun _ => True) = 1 := by
    have hcard : (T.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_ne_zero.mpr hTne)
    simp [finsetProb_eq_card_div, hcard]
  have hbounds := finsetProb_bounds_of_fiberwise T mid Ev (fun _ => True)
    (L := max 0 ((1 / 2 : ℝ) ^ w - (1 / 2 : ℝ) ^ s))
    (U := (1 / 2 : ℝ) ^ w + (1 / 2 : ℝ) ^ s)
    (le_max_left _ _) (fun _ _ _ => trivial) (by
      intro b hb _
      have hbnd := abs_le.mp (hfiber b hb)
      exact ⟨max_le (finsetProb_nonneg _ _) (by linarith), by linarith⟩)
  rw [hone, mul_one, mul_one] at hbounds
  rw [condProb_eq_finsetProb]
  change |finsetProb T Ev - (1 / 2 : ℝ) ^ w| ≤ (1 / 2 : ℝ) ^ s
  exact abs_le.mpr ⟨by linarith [le_max_right 0 ((1 / 2 : ℝ) ^ w - (1 / 2 : ℝ) ^ s)],
    by linarith⟩



/-- The parameter action fixes the prefix space and sends its standard
intermediate space to any flag through that prefix. Actual advice images
may have arbitrary rank. -/
theorem exists_parameterFlag_reparam {q e d : ℕ} (hqe : q ≤ e) (hed : e ≤ d)
    (H : Submodule (ZMod 2) (F2Vec (Fin d)))
    (hSH : lowSpace (hqe.trans hed) ≤ H)
    (hr : Module.finrank (ZMod 2) H = e) :
    ∃ g : F2Vec (Fin d) ≃ₗ[ZMod 2] F2Vec (Fin d),
      (lowSpace (hqe.trans hed)).map g.toLinearMap = lowSpace (hqe.trans hed) ∧
      (lowSpace hed).map g.toLinearMap = H := by
  classical
  have hstd : LinearIndependent (ZMod 2) (stdBasis : Fin d → F2Vec (Fin d)) := by
    have hb : (fun i : Fin d => (Pi.basisFun (ZMod 2) (Fin d)) i) = stdBasis := by
      funext i
      ext j
      simp [Pi.basisFun_apply, stdBasis, Pi.single_apply, eq_comm]
    rw [← hb]
    exact (Pi.basisFun (ZMod 2) (Fin d)).linearIndependent
  have hvq := hstd.comp (Fin.castLE (hqe.trans hed)) (Fin.castLE_injective _)
  have hvH : ∀ i : Fin q, stdBasis (Fin.castLE (hqe.trans hed) i) ∈ H := by
    intro i
    apply hSH
    exact ⟨stdBasis i, embedLow_stdBasis _ i⟩
  obtain ⟨u, hu, huH, huq⟩ := exists_fin_extend hqe (le_of_eq hr.symm)
    (fun i : Fin q => stdBasis (Fin.castLE (hqe.trans hed) i)) hvq hvH
  obtain ⟨g, -, -, hgu⟩ := exists_linearEquiv_of_families
    (S := Finset.univ) (fun i : Fin e => stdBasis (Fin.castLE hed i)) u
    (hstd.comp (Fin.castLE hed) (Fin.castLE_injective _)) hu
    (by intro i; simp [coordSubspace]) (by intro i; simp [coordSubspace])
  have hspan : Submodule.span (ZMod 2) (Set.range u) = H := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_
    · rintro z ⟨i, rfl⟩
      exact huH i
    · rw [finrank_span_eq_card hu, Fintype.card_fin, hr]
  have hlow : ∀ {n : ℕ} (hn : n ≤ d), lowSpace hn =
      Submodule.span (ZMod 2) (Set.range fun i : Fin n => stdBasis (Fin.castLE hn i)) := by
    intro n hn
    unfold lowSpace
    rw [range_eq_span_image_stdBasis]
    simp_rw [embedLow_stdBasis]
  refine ⟨g, ?_, ?_⟩
  · rw [hlow (hqe.trans hed), Submodule.map_span, ← Set.range_comp]
    congr 2
    funext i
    change g (stdBasis (Fin.castLE (hqe.trans hed) i)) =
      stdBasis (Fin.castLE (hqe.trans hed) i)
    rw [show Fin.castLE (hqe.trans hed) i = Fin.castLE hed (Fin.castLE hqe i)
      from Fin.ext rfl, hgu, huq]
    congr 1
  · rw [hlow hed, Submodule.map_span, ← Set.range_comp, ← hspan]
    congr 2
    exact funext hgu

/-- Raw advice at a fixed prefix has the same joint image law after averaging
parameter flags. This does not assert that its physical images have full rank. -/
theorem condProb_rawAdvice_parameterFlag_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {t q e d s : ℕ} (J : Finset (Fin t)) (Es : Fin t → Finset ι)
    (hqe : q ≤ e) (hed : e ≤ d)
    (Q : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)))
    (Evt : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)) →
      Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)) → Prop) :
    condProb (adviceFinset (q := advLength d s) J Es)
      (fun A => Mspan J s A (lowSpace (hqe.trans hed)) = Q)
      (fun A => Evt (Mspan J s A (lowSpace hed)) (sigmaAdv J s A)) =
    finsetProb ((Grassmann.zoom e (lowSpace (hqe.trans hed)) ⊤) ×ˢ
      ((adviceFinset (q := advLength d s) J Es).filter
        fun A => Mspan J s A (lowSpace (hqe.trans hed)) = Q))
      (fun z => Evt (Mspan J s z.2 z.1.1) (sigmaAdv J s z.2)) := by
  classical
  let T := (adviceFinset (q := advLength d s) J Es).filter
    fun A => Mspan J s A (lowSpace (hqe.trans hed)) = Q
  let Flags := Grassmann.zoom e (lowSpace (hqe.trans hed)) ⊤
  have hrank : Module.finrank (ZMod 2) (lowSpace (hqe.trans hed)) = q := by
    unfold lowSpace
    rw [LinearMap.finrank_range_of_inj, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    intro u v huv
    funext i
    have hi := congrArg (fun z => z (Fin.castLE (hqe.trans hed) i)) huv
    simp only [embedLow_apply, Fin.val_castLE, dite_eq_left i.2] at hi
    exact hi
  have hFlags : Flags.Nonempty := by
    apply Grassmann.zoom_nonempty le_top
    · rw [hrank]
      exact hqe
    · rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
      exact hed
  have hprob : ∀ H ∈ Flags,
      finsetProb T (fun A => Evt (Mspan J s A H.1) (sigmaAdv J s A)) =
      finsetProb T (fun A => Evt (Mspan J s A (lowSpace hed)) (sigmaAdv J s A)) := by
    intro H hH
    obtain ⟨g, hgS, hgE⟩ := exists_parameterFlag_reparam hqe hed H.1
      (Grassmann.mem_zoom_top.1 hH) H.2
    have hc := card_filter_adviceFinset_reparam (s := s) J Es g
      (fun A => Mspan J s A (lowSpace (hqe.trans hed)) = Q ∧
        Evt (Mspan J s A (lowSpace hed)) (sigmaAdv J s A))
    simp_rw [Mspan_reparamAdvice, hgS, hgE, sigmaAdv_reparamAdvice] at hc
    rw [finsetProb_eq_card_div, finsetProb_eq_card_div]
    unfold T
    rw [Finset.filter_filter, Finset.filter_filter, hc]
    congr 3
    ext A
    simp
  have havg := abs_finsetProb_product_sub_le Flags T hFlags
    (fun H A => Evt (Mspan J s A H.1) (sigmaAdv J s A))
    (finsetProb T fun A => Evt (Mspan J s A (lowSpace hed)) (sigmaAdv J s A)) 0
    (by intro H hH; rw [hprob H hH, sub_self, abs_zero])
  have heq := abs_eq_zero.mp (le_antisymm havg (abs_nonneg _))
  rw [sub_eq_zero] at heq
  exact heq.symm

/-- Lemma6.25's window count in the parameter domain: if the full raw image
leaves W, at most one parameter hyperplane has image in W, and its actual
image is the intersection of the full image with W. -/
theorem card_rawParameterFlags_le_window {ι : Type*} [Fintype ι] [DecidableEq ι]
    {t e r s : ℕ} (J : Finset (Fin t)) (A : MixedAdvice ι t (e + 1) r)
    (S : Submodule (ZMod 2) (F2Vec (Fin (e + 1))))
    (W : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)))
    (hnot : ¬ sigmaAdv J s A ≤ W) :
    ((Grassmann.zoom e S ⊤).filter fun H => Mspan J s A H.1 ≤ W).card ≤ 1 ∧
      ∀ H ∈ (Grassmann.zoom e S ⊤).filter (fun H => Mspan J s A H.1 ≤ W),
        Mspan J s A H.1 = sigmaAdv J s A ⊓ W := by
  classical
  let N := W.comap (mvecLin J s A)
  have hNlt : N < ⊤ := by
    apply lt_top_iff_ne_top.2
    intro heq
    apply hnot
    rw [sigmaAdv_eq_Mspan_top, Mspan, Submodule.map_le_iff_le_comap]
    exact le_of_eq heq.symm
  have heq : ∀ H ∈ (Grassmann.zoom e S ⊤).filter (fun H => Mspan J s A H.1 ≤ W),
      H.1 = N := by
    intro H hH
    have hHN : H.1 ≤ N := Submodule.map_le_iff_le_comap.1 (Finset.mem_filter.1 hH).2
    apply Hardness.FourToOne.flag_eq_of_lt hHN hNlt
    rw [H.2, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  constructor
  · apply Finset.card_le_one.2
    intro H hH K hK
    apply Subtype.ext
    rw [heq H hH, heq K hK]
  · intro H hH
    rw [heq H hH, Mspan, Submodule.map_comap_eq, sigmaAdv]

/-- Lemma6.25's disagreement count, retaining actual raw images: a table
entry differing from f on its full image can agree on at most one parameter
hyperplane. The witness is the pullback of the nonzero difference functional. -/
theorem card_rawParameterFlags_restrict_agreement_le_one
    {ι : Type*} [Fintype ι] [DecidableEq ι] {t e r s : ℕ}
    (J : Finset (Fin t)) (A : MixedAdvice ι t (e + 1) r)
    (S : Submodule (ZMod 2) (F2Vec (Fin (e + 1)))) (F : PacketTable t ι)
    (f : F2Vec (Fin t × ι × ι) →ₗ[ZMod 2] ZMod 2)
    (hnot : ¬ ∃ φ, F (sigmaAdv J s A) = some φ ∧
      ∀ v : sigmaAdv J s A, φ v = f v) :
    ((Grassmann.zoom e S ⊤).filter fun H =>
      ∃ φ, F (sigmaAdv J s A) = some φ ∧
        ∀ v : sigmaAdv J s A, (v : F2Vec (Fin t × ι × ι)) ∈ Mspan J s A H.1 →
          φ v = f v).card ≤ 1 := by
  classical
  let Fil := (Grassmann.zoom e S ⊤).filter fun H =>
    ∃ φ, F (sigmaAdv J s A) = some φ ∧
      ∀ v : sigmaAdv J s A, (v : F2Vec (Fin t × ι × ι)) ∈ Mspan J s A H.1 →
        φ v = f v
  change Fil.card ≤ 1
  rcases Fil.eq_empty_or_nonempty with hemp | ⟨H₀, hH₀⟩
  · simp [hemp]
  obtain ⟨φ, hφ, -⟩ := (Finset.mem_filter.1 hH₀).2
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend (φ - f.domRestrict (sigmaAdv J s A))
  have hval : ∀ v : sigmaAdv J s A,
      ψ (v : F2Vec (Fin t × ι × ι)) = φ v - f v := by
    intro v
    have hh := LinearMap.congr_fun hψ v
    exact hh
  have hnotker : ¬ sigmaAdv J s A ≤ LinearMap.ker ψ := by
    intro hker
    apply hnot
    refine ⟨φ, hφ, ?_⟩
    intro v
    have hv : ψ (v : F2Vec (Fin t × ι × ι)) = 0 := hker v.2
    rw [hval] at hv
    exact sub_eq_zero.1 hv
  have hsub : Fil ⊆ (Grassmann.zoom e S ⊤).filter fun H =>
      Mspan J s A H.1 ≤ LinearMap.ker ψ := by
    intro H hH
    refine Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hH).1, ?_⟩
    obtain ⟨φ', hφ', hag⟩ := (Finset.mem_filter.1 hH).2
    have hph : φ' = φ := Option.some_injective _ (hφ'.symm.trans hφ)
    subst φ'
    intro v hv
    have hvK : v ∈ sigmaAdv J s A := by
      obtain ⟨u, -, rfl⟩ := (mem_Mspan.1 hv)
      exact ⟨u, mvecLin_apply J s A u⟩
    rw [LinearMap.mem_ker, hval ⟨v, hvK⟩, hag ⟨v, hvK⟩ hv, sub_self]
  exact (Finset.card_le_card hsub).trans
    (card_rawParameterFlags_le_window J A S (LinearMap.ker ψ) hnotker).1


/-- The two-extension average (6.10), before cancellation of its window
denominator, under the unchanged raw prefix conditioning. -/
theorem rawAdvice_two_extension_average {ι : Type*} [Fintype ι] [DecidableEq ι]
    {t q d s : ℕ} (J : Finset (Fin t)) (Es : Fin t → Finset ι) (hqd : q ≤ d)
    (Q W Y : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) (hWY : W ≤ Y)
    (hdim : Module.finrank (ZMod 2) W + 1 = Module.finrank (ZMod 2) Y)
    (F : PacketTable t ι) (f : F2Vec (Fin t × ι × ι) →ₗ[ZMod 2] ZMod 2) :
    ∃ h : F2Vec (Fin t × ι × ι) →ₗ[ZMod 2] ZMod 2,
      (∀ v ∈ W, h v = 0) ∧
      2 * condProb (adviceFinset (q := advLength d s) J Es)
        (fun A => Mspan J s A (lowSpace hqd) = Q)
        (fun A => sigmaAdv J s A ≤ W ∧ ∃ φ, F (sigmaAdv J s A) = some φ ∧
          ∀ v : sigmaAdv J s A, φ v = f v) +
      condProb (adviceFinset (q := advLength d s) J Es)
        (fun A => Mspan J s A (lowSpace hqd) = Q)
        (fun A => sigmaAdv J s A ≤ Y ∧ ¬ sigmaAdv J s A ≤ W ∧
          ∃ φ, F (sigmaAdv J s A) = some φ ∧
            ∀ v : sigmaAdv J s A, (v : F2Vec (Fin t × ι × ι)) ∈ W → φ v = f v) ≤
      condProb (adviceFinset (q := advLength d s) J Es)
        (fun A => Mspan J s A (lowSpace hqd) = Q)
        (fun A => sigmaAdv J s A ≤ Y ∧ ∃ φ, F (sigmaAdv J s A) = some φ ∧
          ∀ v : sigmaAdv J s A, φ v = f v) +
      condProb (adviceFinset (q := advLength d s) J Es)
        (fun A => Mspan J s A (lowSpace hqd) = Q)
        (fun A => sigmaAdv J s A ≤ Y ∧ ∃ φ, F (sigmaAdv J s A) = some φ ∧
          ∀ v : sigmaAdv J s A, φ v = (f + h) v) := by
  classical
  have hproper : W < Y := lt_of_le_of_ne hWY (by intro hEq; rw [hEq] at hdim; omega)
  obtain ⟨u, huY, huW⟩ : ∃ u ∈ Y, u ∉ W := by
    by_contra hcon
    push Not at hcon
    exact not_le_of_gt hproper hcon
  obtain ⟨h, hhu, hhW⟩ := Submodule.exists_le_ker_of_notMem huW
  have hnotY : ¬ Y ≤ LinearMap.ker h := fun hcon => hhu (hcon huY)
  have hker : W = Y ⊓ LinearMap.ker h :=
    Hardness.FourToOne.flag_eq_inf_of_not_le hWY hhW hnotY hdim
  have hhWval : ∀ v ∈ W, h v = 0 := fun v hv => hhW hv
  have hkerW : ∀ v ∈ Y, h v = 0 → v ∈ W := by
    intro v hv hz
    rw [hker]
    exact ⟨hv, hz⟩
  have hdicho : ∀ (K : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))),
      K ≤ Y → ¬ K ≤ W →
      (∃ φ, F K = some φ ∧ ∀ v : K, (v : F2Vec (Fin t × ι × ι)) ∈ W → φ v = f v) →
      (∃ φ, F K = some φ ∧ ∀ v : K, φ v = f v) ∨
      (∃ φ, F K = some φ ∧ ∀ v : K, φ v = (f + h) v) := by
    intro K hKY hnot ⟨φ, hφ, hag⟩
    let β := φ - f.domRestrict K
    let θ := h.domRestrict K
    have hβker : ∀ z : K, θ z = 0 → β z = 0 := by
      intro z hz
      have hzW := hkerW z (hKY z.2) hz
      change φ z - f z = 0
      rw [hag z hzW, sub_self]
    obtain ⟨v, hvK, hvW⟩ : ∃ v ∈ K, v ∉ W := by
      by_contra hcon
      push Not at hcon
      exact hnot hcon
    have hv1 : θ ⟨v, hvK⟩ = 1 := by
      have hbin : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
      exact hbin _ fun hz => hvW (hkerW v (hKY hvK) hz)
    have hkey : ∀ z : K, β z = θ z * β ⟨v, hvK⟩ := by
      intro z
      have hz0 : θ (z - θ z • (⟨v, hvK⟩ : K)) = 0 := by
        rw [map_sub, map_smul, hv1, smul_eq_mul, mul_one, sub_self]
      have hb0 := hβker _ hz0
      rw [map_sub, map_smul, smul_eq_mul] at hb0
      exact sub_eq_zero.1 hb0
    have hbin : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases hbin (β ⟨v, hvK⟩) with hb | hb
    · left
      refine ⟨φ, hφ, ?_⟩
      intro z
      have hz := hkey z
      rw [hb, mul_zero] at hz
      exact sub_eq_zero.1 hz
    · right
      refine ⟨φ, hφ, ?_⟩
      intro z
      have hz := hkey z
      rw [hb, mul_one] at hz
      change φ z - f z = h z at hz
      change φ z = f z + h z
      linear_combination hz
  let T := (adviceFinset (q := advLength d s) J Es).filter
    fun A => Mspan J s A (lowSpace hqd) = Q
  let Full := fun (g : F2Vec (Fin t × ι × ι) →ₗ[ZMod 2] ZMod 2)
    (A : MixedAdvice ι t d (advLength d s)) =>
      ∃ φ, F (sigmaAdv J s A) = some φ ∧ ∀ v : sigmaAdv J s A, φ v = g v
  let Base := fun A => sigmaAdv J s A ≤ W ∧ Full f A
  let Cross := fun (A : MixedAdvice ι t d (advLength d s)) =>
    sigmaAdv J s A ≤ Y ∧ ¬ sigmaAdv J s A ≤ W ∧
    ∃ φ, F (sigmaAdv J s A) = some φ ∧
      ∀ v : sigmaAdv J s A, (v : F2Vec (Fin t × ι × ι)) ∈ W → φ v = f v
  let Good₀ := fun A => sigmaAdv J s A ≤ Y ∧ Full f A
  let Good₁ := fun A => sigmaAdv J s A ≤ Y ∧ Full (f + h) A
  have hcard : 2 * (T.filter Base).card + (T.filter Cross).card ≤
      (T.filter Good₀).card + (T.filter Good₁).card := by
    rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Finset.card_filter,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro A hA
    change 2 * (if Base A then 1 else 0) + (if Cross A then 1 else 0) ≤
      (if Good₀ A then 1 else 0) + (if Good₁ A then 1 else 0)
    by_cases hB : Base A
    · obtain ⟨hKW, φ, hφ, hfull⟩ := hB
      have hB : Base A := ⟨hKW, φ, hφ, hfull⟩
      have hG₀ : Good₀ A := ⟨hKW.trans hWY, φ, hφ, hfull⟩
      have hG₁ : Good₁ A := by
        refine ⟨hKW.trans hWY, φ, hφ, ?_⟩
        intro v
        rw [LinearMap.add_apply, hhWval v (hKW v.2), add_zero]
        exact hfull v
      have hC : ¬ Cross A := fun hC => hC.2.1 hKW
      simp [hB, hC, hG₀, hG₁]
    · by_cases hC : Cross A
      · rcases hdicho (sigmaAdv J s A) hC.1 hC.2.1 hC.2.2 with hG | hG
        · have hG₀ : Good₀ A := ⟨hC.1, hG⟩
          simp only [ite_eq_right hB, ite_eq_left hC, ite_eq_left hG₀, mul_zero, zero_add]
          omega
        · have hG₁ : Good₁ A := ⟨hC.1, hG⟩
          simp only [ite_eq_right hB, ite_eq_left hC, ite_eq_left hG₁, mul_zero, zero_add]
          omega
      · simp [hB, hC]
  refine ⟨h, hhWval, ?_⟩
  change 2 * finsetProb T Base + finsetProb T Cross ≤
    finsetProb T Good₀ + finsetProb T Good₁
  rw [finsetProb_eq_card_div, finsetProb_eq_card_div,
    finsetProb_eq_card_div, finsetProb_eq_card_div]
  have hR : 2 * ((T.filter Base).card : ℝ) + ((T.filter Cross).card : ℝ) ≤
      ((T.filter Good₀).card : ℝ) + ((T.filter Good₁).card : ℝ) := by
    exact_mod_cast hcard
  calc
    2 * (((T.filter Base).card : ℝ) / (T.card : ℝ)) +
        ((T.filter Cross).card : ℝ) / (T.card : ℝ) =
      (2 * ((T.filter Base).card : ℝ) + ((T.filter Cross).card : ℝ)) / (T.card : ℝ) := by ring
    _ ≤ (((T.filter Good₀).card : ℝ) + ((T.filter Good₁).card : ℝ)) / (T.card : ℝ) :=
      div_le_div_of_nonneg_right hR (Nat.cast_nonneg _)
    _ = ((T.filter Good₀).card : ℝ) / (T.card : ℝ) +
        ((T.filter Good₁).card : ℝ) / (T.card : ℝ) := by ring

end Hardness.FourToOne.Inner.RawWindows
