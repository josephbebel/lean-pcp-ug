import Hardness.FourToOne.Inner.Covering
import Hardness.FourToOne.Middle.SmallCutoff

/-!
# Edge agreement and Bob-answerability (Lemmas 6.46 and 6.54 of TR26-179)

This file proves Lemma 6.46 and Lemma 6.54 of TR26-179, "On the Hardness of 4-to-1 Games with
Perfect Completeness", together with the global answerability bound Equation (6.23).

Under the inner distribution `dInPlus`, fixing Alice's packet and Bob's question leaves Alice's
lower span uniform among the `ℓ₁`-dimensional subspaces (hyperplanes) of Bob's upper span,
provided the upper span has its full dimension `ℓ₁ + 1` (`dinProb_dInPlus_upper_lower`). This
is the sampling input to Equations (6.12)-(6.13); it does not require saturated advice.

## Main results

* `sq_dinCond_vrf_upper_le`: Step 1 of Lemma 6.46. On the fibre of a packet and a full-rank Bob
  question, the squared verification probability is at most the fraction of agreeing pairs of
  distinct hyperplanes plus the diagonal term `1/N`.
* `vrf3AlicePacket_sq_le_edge_add_errors`: Step 2. Jensen over Bob's question, the comparison of
  Bob's upper-span law with the uniform law (Proposition 6.45, `halfL1_upperSpanLaw_le`) and the
  count of Grassmann edges. Upper spans of deficient rank get the trivial bound `1` in
  `upperEdgeBound`.
* `prob_subEdgeAgrees_ge_vrf_sq_sub`: Lemma 6.46, with the paper's error `2^(-ℓ₁)`.
* `prob_answerableBob_ge`: Lemma 6.54 for `q₀ ≥ 40`, at the packet verification threshold
  `2^(-q₀/40-2)`.
* `prob_answerableBob_global_ge`, `prob_answerableBob_global_ge_of_five_le_q₀`,
  `prob_answerableBob_global_ge_of_eight_le_q₀`, `prob_answerableBob_global_ge_of_twentyOne_le_q₀`:
  Equation (6.23), the lower bound `exp(-(3/2)ℓ₁²)` on the probability that Bob's zoom-in is
  answerable, for `q₀ ≥ 40`, `5 ≤ q₀ < 8`, `8 ≤ q₀ < 21` and `21 ≤ q₀ < 40`.
-/

noncomputable section
open scoped BigOperators Classical
namespace Hardness.FourToOne.Inner
open FourToOne.Middle FourToOne.Outer Probability Games
attribute [local instance] Fintype.ofFinite

/-- For a uniformly random linear automorphism `h`, the image `h(S)` of a fixed subspace `S` is
uniform among the subspaces of dimension `dim S`. -/
theorem finsetProb_GL_subspace {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Finite E] [Module.Finite (ZMod 2) E]
    [Fintype (E ≃ₗ[ZMod 2] E)] [Fintype (Submodule (ZMod 2) E)]
    (S : Submodule (ZMod 2) E)
    (P : Submodule (ZMod 2) E → Prop) :
    finsetProb (Finset.univ : Finset (E ≃ₗ[ZMod 2] E))
      (fun h => P (S.map h.toLinearMap))
      = finsetProb (Finset.univ.filter fun Q : Submodule (ZMod 2) E =>
          Module.finrank (ZMod 2) Q = Module.finrank (ZMod 2) S) P := by
  classical
  let T := Finset.univ.filter fun Q : Submodule (ZMod 2) E =>
    Module.finrank (ZMod 2) Q = Module.finrank (ZMod 2) S
  let k := (Finset.univ.filter fun h : E ≃ₗ[ZMod 2] E => S.map h.toLinearMap = S).card
  have hk : 0 < k := by
    apply Finset.card_pos.mpr
    refine ⟨LinearEquiv.refl _ _, ?_⟩
    simp
  have hmem (h : E ≃ₗ[ZMod 2] E) : S.map h.toLinearMap ∈ T := by
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
    exact h.finrank_map_eq S
  have hfib (Q : Submodule (ZMod 2) E) (hQ : Q ∈ T) :
      (Finset.univ.filter fun h : E ≃ₗ[ZMod 2] E => S.map h.toLinearMap = Q).card = k := by
    have hdim : Module.finrank (ZMod 2) S = Module.finrank (ZMod 2) Q :=
      (Finset.mem_filter.mp hQ).2.symm
    obtain ⟨a, ha⟩ := exists_linearEquiv_map_eq S Q hdim rfl
    refine Finset.card_nbij' (fun h : E ≃ₗ[ZMod 2] E => h.trans a.symm)
      (fun h : E ≃ₗ[ZMod 2] E => h.trans a) ?_ ?_ ?_ ?_
    · intro h hh
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
      rw [LinearEquiv.coe_trans, Submodule.map_comp]
      rw [hh, ← ha, ← Submodule.map_comp]
      simp
    · intro h hh
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
      rw [LinearEquiv.coe_trans, Submodule.map_comp]
      rw [hh, ha]
    · intro h _; ext x; simp
    · intro h _; ext x; simp
  have hcount (R : Submodule (ZMod 2) E → Prop) :
      (Finset.univ.filter fun h : E ≃ₗ[ZMod 2] E => R (S.map h.toLinearMap)).card
        = (T.filter R).card * k := by
    have hc := Finset.card_eq_sum_card_fiberwise
      (f := fun h : E ≃ₗ[ZMod 2] E => S.map h.toLinearMap)
      (t := T.filter R)
      (s := Finset.univ.filter fun h : E ≃ₗ[ZMod 2] E => R (S.map h.toLinearMap))
      (by intro h hh; exact Finset.mem_filter.mpr ⟨hmem h, (Finset.mem_filter.mp hh).2⟩)
    rw [hc]
    calc
      _ = ∑ Q ∈ T.filter R, k := by
        apply Finset.sum_congr rfl
        intro Q hQ
        have hRQ := (Finset.mem_filter.mp hQ).2
        have heq :
            ((Finset.univ.filter fun h : E ≃ₗ[ZMod 2] E => R (S.map h.toLinearMap)).filter
                fun h => S.map h.toLinearMap = Q)
              = Finset.univ.filter fun h : E ≃ₗ[ZMod 2] E => S.map h.toLinearMap = Q := by
          ext h
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · exact And.right
          · intro he; exact ⟨he.symm ▸ hRQ, he⟩
        rw [heq]
        exact hfib Q (Finset.mem_filter.mp hQ).1
      _ = _ := by simp
  have htotal : Fintype.card (E ≃ₗ[ZMod 2] E) = T.card * k := by
    simpa using hcount (fun _ => True)
  rw [finsetProb_eq_card_div, finsetProb_eq_card_div, hcount P, Finset.card_univ,
    htotal, Nat.cast_mul, Nat.cast_mul]
  have hkR : (k : ℝ) ≠ 0 := by positivity
  exact mul_div_mul_right _ _ hkR

/-- Conditioned on the upper span `Mspan J s A U` being a fixed subspace `K` of full dimension
`dim U` (an event of positive probability), the lower span `Mspan J s A S` of uniformly random
advice `A` is uniform among the `dim S`-dimensional subspaces of `K`. -/
theorem condProb_rawAdvice_lowerSpan_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {t d s : ℕ} (J : Finset (Fin t)) (Es : Fin t → Finset ι)
    (S U : Submodule (ZMod 2) (F2Vec (Fin d))) (hSU : S ≤ U)
    (K : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)))
    (hK : Module.finrank (ZMod 2) K = Module.finrank (ZMod 2) U)
    (hpos : 0 < finsetProb (adviceFinset (ℓ := d) (q := advLength d s) J Es)
      (fun A => Mspan J s A U = K))
    (E : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)) → Prop) :
    condProb (adviceFinset (ℓ := d) (q := advLength d s) J Es)
      (fun A => Mspan J s A U = K) (fun A => E (Mspan J s A S))
      = finsetProb (grOf K (Module.finrank (ZMod 2) S)) E := by
  classical
  let C := (adviceFinset (ℓ := d) (q := advLength d s) J Es).filter
    fun A => Mspan J s A U = K
  have hC : 0 < C.card := by
    rw [finsetProb_eq_card_div] at hpos
    have hnum : (0 : ℝ) < (C.card : ℝ) := by
      apply pos_of_mul_pos_left
        (show 0 < (C.card : ℝ) *
            ((adviceFinset (ℓ := d) (q := advLength d s) J Es).card : ℝ)⁻¹ by
          simpa [div_eq_mul_inv] using hpos)
      positivity
    exact_mod_cast hnum
  obtain ⟨A₀, hA₀⟩ := Finset.card_pos.mp hC
  let f := (mvecLin J s A₀).domRestrict U
  have hf : LinearMap.range f = K := by
    rw [LinearMap.range_domRestrict]
    exact (Finset.mem_filter.mp hA₀).2
  have hfinj : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply Submodule.finrank_eq_zero.mp
    have h := f.finrank_range_add_finrank_ker
    rw [hf, hK] at h
    omega
  letI : Fintype U := Fintype.ofFinite U
  haveI : Finite (U ≃ₗ[ZMod 2] U) :=
    Finite.of_injective LinearEquiv.toEquiv LinearEquiv.toEquiv_injective
  letI : Fintype (U ≃ₗ[ZMod 2] U) := Fintype.ofFinite _
  let orbit (h : U ≃ₗ[ZMod 2] U) :=
    (S.comap U.subtype).map (f.comp h.toLinearMap)
  have hatom (Q : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) :
      (C.filter (fun A => Mspan J s A S = Q)).card * Fintype.card (U ≃ₗ[ZMod 2] U)
        = C.card * (Finset.univ.filter fun h => orbit h = Q).card := by
    have h := card_advice_prefix_joint (s := s) J Es S U U hSU le_rfl K K Q f hf
    simpa only [C, orbit, Finset.filter_filter, and_self, and_self_left] using h
  have hmul :
      (C.filter fun A => E (Mspan J s A S)).card * Fintype.card (U ≃ₗ[ZMod 2] U)
        = C.card * (Finset.univ.filter fun h => E (orbit h)).card := by
    have hc := Finset.sum_card_fiberwise_eq_card_filter C
      (Finset.univ.filter E) (fun A => Mspan J s A S)
    have hg := Finset.sum_card_fiberwise_eq_card_filter Finset.univ
      (Finset.univ.filter E) orbit
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc hg
    rw [← hc, ← hg, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun Q _ => hatom Q
  have hlaw :
      condProb (adviceFinset (ℓ := d) (q := advLength d s) J Es)
        (fun A => Mspan J s A U = K) (fun A => E (Mspan J s A S))
        = finsetProb Finset.univ (fun h => E (orbit h)) := by
    rw [condProb_eq_finsetProb, finsetProb_eq_card_div, finsetProb_eq_card_div]
    have hCR : (C.card : ℝ) ≠ 0 := by positivity
    have hGR : (Fintype.card (U ≃ₗ[ZMod 2] U) : ℝ) ≠ 0 := by
      exact_mod_cast (Fintype.card_ne_zero : Fintype.card (U ≃ₗ[ZMod 2] U) ≠ 0)
    rw [Finset.card_univ]
    apply (div_eq_div_iff hCR hGR).mpr
    exact_mod_cast (hmul.trans (Nat.mul_comm _ _))
  rw [hlaw]
  change finsetProb Finset.univ
    (fun h : U ≃ₗ[ZMod 2] U => E ((S.comap U.subtype).map (f.comp h.toLinearMap))) = _
  clear_value f
  have hGL := finsetProb_GL_subspace (S.comap U.subtype) (fun Q => E (Q.map f))
  simp_rw [← Submodule.map_comp] at hGL
  rw [show finsetProb Finset.univ (fun h : U ≃ₗ[ZMod 2] U =>
      E ((S.comap U.subtype).map (f.comp h.toLinearMap))) =
      finsetProb (Finset.univ.filter fun Q : Submodule (ZMod 2) U =>
        Module.finrank (ZMod 2) Q = Module.finrank (ZMod 2) (S.comap U.subtype))
        (fun Q => E (Q.map f)) from hGL]
  have hSdim : Module.finrank (ZMod 2) (S.comap U.subtype) =
      Module.finrank (ZMod 2) S := (Submodule.comapSubtypeEquivOfLe hSU).finrank_eq
  symm
  refine finsetProb_eq_of_bij (grOf K (Module.finrank (ZMod 2) S))
    (Finset.univ.filter fun Q : Submodule (ZMod 2) U =>
      Module.finrank (ZMod 2) Q = Module.finrank (ZMod 2) (S.comap U.subtype))
    (Submodule.map f) ?_ ?_ ?_ E
  · intro Q hQ
    apply mem_grOf.mpr
    refine ⟨?_, ?_⟩
    · rintro x ⟨u, hu, rfl⟩
      rw [← hf]
      exact LinearMap.mem_range_self f u
    · rw [← (Submodule.equivMapOfInjective f hfinj Q).finrank_eq]
      exact (Finset.mem_filter.mp hQ).2.trans hSdim
  · intro Q _ Q' _ h
    exact Submodule.map_injective_of_injective hfinj h
  · intro L hL
    obtain ⟨hLK, hdL⟩ := mem_grOf.mp hL
    refine ⟨L.comap f, ?_, ?_⟩
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      have hmap : (L.comap f).map f = L := by
        rw [Submodule.map_comap_eq, hf, inf_eq_right.mpr hLK]
      rw [hSdim, (Submodule.equivMapOfInjective f hfinj (L.comap f)).finrank_eq,
        hmap, hdL]
    · rw [Submodule.map_comap_eq, hf, inf_eq_right.mpr hLK]

/-- The joint lower-span law in Lemma 6.46: under `dInPlus`, for Alice's packet `pa` and a Bob
question `x` whose upper span has dimension `ℓ₁ + 1`, the probability of the packet, the
question and an event `E` of Alice's lower span equals the probability of the packet and the
question times the uniform probability of `E` over the hyperplanes of the upper span. The
identity holds also when the joint fibre has probability zero. -/
theorem dinProb_dInPlus_upper_lower {V : Type*} [Fintype V] [LinearOrder V]
    (H : Hypergraph3 V) (k ell₁ ell₂ t s q₀ : ℕ)
    (hq₀ : q₀ ≤ 2*ell₁) (hell₁ : 1 ≤ ell₁) (β : NNReal) (hβ : β ≤ 1)
    [NeZero t] [Nonempty (EdgeChoice H k)] (pa : AlicePacket3 H k t)
    (x : BobQ3 V k t) (hx : Module.finrank (ZMod 2) x.2.2 = ell₁+1)
    (E : Submodule (ZMod 2) (PacketVec V k t) → Prop) :
    dinProb (dInPlus H k ell₁ ell₂ t s q₀ hq₀ hell₁ β hβ)
        (fun z => alicePacket3 z.1 = pa ∧ z.2.2 = x ∧ E z.1.2.2)
      = dinProb (dInPlus H k ell₁ ell₂ t s q₀ hq₀ hell₁ β hβ)
          (fun z => alicePacket3 z.1 = pa ∧ z.2.2 = x)
        * finsetProb (grOf x.2.2 ell₁) E := by
  classical
  let S := lowSpace (by omega : ell₁ ≤ 2*ell₁)
  let U := lowSpace (by omega : ell₁+1 ≤ 2*ell₁)
  have hSU : S ≤ U := lowSpace_mono (by omega) _ _
  have hdim {n d : ℕ} (hnd : n ≤ d) :
      Module.finrank (ZMod 2) (lowSpace hnd) = n := by
    have hi : Function.Injective (embedLow hnd) := by
      intro u v huv
      funext b
      have h := congrFun huv (Fin.castLE hnd b)
      simpa only [embedLow_apply, Fin.val_castLE, dite_eq_left b.2] using h
    rw [lowSpace, LinearMap.finrank_range_of_inj hi,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hraw (c : Fin t) (Es : Fin t → Finset (VertexIndex V k)) :
      finsetProb (adviceFinset (ℓ := 2*ell₁) (q := advLength (2*ell₁) s) (critOne c) Es)
        (fun A => Mspan (critOne c) s A U = x.2.2 ∧ E (Mspan (critOne c) s A S))
        = finsetProb (adviceFinset (ℓ := 2*ell₁) (q := advLength (2*ell₁) s) (critOne c) Es)
          (fun A => Mspan (critOne c) s A U = x.2.2)
          * finsetProb (grOf x.2.2 ell₁) E := by
    let T := adviceFinset (ℓ := 2*ell₁) (q := advLength (2*ell₁) s) (critOne c) Es
    by_cases hp : 0 < finsetProb T (fun A => Mspan (critOne c) s A U = x.2.2)
    · have h := condProb_rawAdvice_lowerSpan_eq (critOne c) Es S U hSU x.2.2
        (hx.trans (hdim _).symm) hp E
      have hm := condProb_mul_finsetProb T
        (fun A => Mspan (critOne c) s A U = x.2.2)
        (fun A => E (Mspan (critOne c) s A S))
      rw [h, show Module.finrank (ZMod 2) S = ell₁ from hdim _] at hm
      exact hm.symm.trans (mul_comm _ _)
    · have hz : finsetProb T (fun A => Mspan (critOne c) s A U = x.2.2) = 0 :=
        le_antisymm (le_of_not_gt hp) (finsetProb_nonneg _ _)
      have hle : finsetProb T
          (fun A => Mspan (critOne c) s A U = x.2.2 ∧ E (Mspan (critOne c) s A S))
          ≤ 0 := by
        rw [← hz]
        exact finsetProb_mono _ fun _ _ h => h.1
      change finsetProb T _ = finsetProb T _ * _
      rw [hz, zero_mul]
      exact le_antisymm hle (finsetProb_nonneg _ _)
  have hsigma (c : Fin t) (p : ℕ) (hp : p ≤ 2*ell₁)
      (A : MixedAdvice (VertexIndex V k) t (2*ell₁) (advLength (2*ell₁) s)) :
      sigmaSub c ell₁ s p hp A = Mspan (critOne c) s A (lowSpace hp) := by
    rw [sigmaSub, Mspan_lowSpace (critOne c) s hp (advLength_sub_le hp) le_rfl]
  simp only [dInPlus, dinProb_bind, dinProb_map]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro Es _
  rw [mul_assoc, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro w _
  rw [mul_assoc]
  congr 1
  simp only [dinProb, uniformAdvice, prob_uniformOnFinset, Prod.ext_iff, hsigma]
  by_cases ho : Es = pa.1 ∧ w.2.1 = pa.2 ∧ w.2.2.1 = x.1 ∧ w.2.2.2 = x.2.1
  · obtain ⟨h1, h2, h3, h4⟩ := ho
    simp only [h1, h2, h3, h4, true_and, and_true]
    convert hraw w.1 w.2.2.1 using 1 <;>
      simp [h3, FourToOne.finsetProb, finsetProb, S, U, and_comm]
    left
    congr 1
  · have hf (A : MixedAdvice (VertexIndex V k) t (2*ell₁) (advLength (2*ell₁) s)) :
        ¬ ((Es = pa.1 ∧ w.2.1 = pa.2) ∧
          w.2.2.1 = x.1 ∧ w.2.2.2 = x.2.1 ∧
          Mspan (critOne w.1) s A U = x.2.2) := by tauto
    have hfE (A : MixedAdvice (VertexIndex V k) t (2*ell₁) (advLength (2*ell₁) s)) :
        ¬ ((Es = pa.1 ∧ w.2.1 = pa.2) ∧
          (w.2.2.1 = x.1 ∧ w.2.2.2 = x.2.1 ∧
          Mspan (critOne w.1) s A U = x.2.2) ∧
          E (Mspan (critOne w.1) s A S)) := by tauto
    simp [FourToOne.finsetProb, hf, hfE, S, U]

/-- Lemma 6.46 Step 1 (Equations (6.12)-(6.13)), with the diagonal term: for Alice's packet `pa`
and a Bob question `x` whose upper span has dimension `ℓ₁ + 1`, the squared conditional
verification probability is at most the number of agreeing pairs of distinct hyperplanes
(`edgeFibre`) divided by `N²`, plus `1/N`, where `N` is the number of hyperplanes of the upper
span. -/
theorem sq_dinCond_vrf_upper_le {V : Type*} [Fintype V] [LinearOrder V]
    (H : Hypergraph3 V) (k ell₁ ell₂ t s q₀ : ℕ)
    (hq₀ : q₀ ≤ 2*ell₁) (hell₁ : 1 ≤ ell₁) (β : NNReal) (hβ : β ≤ 1)
    [NeZero t] [Nonempty (EdgeChoice H k)] (pa : AlicePacket3 H k t)
    (x : BobQ3 V k t) (hx : Module.finrank (ZMod 2) x.2.2 = ell₁+1)
    (F : AliceTable3 H k t) (G : BobTable3 V k t) :
    (dinCond (dInPlus H k ell₁ ell₂ t s q₀ hq₀ hell₁ β hβ)
      (fun z => alicePacket3 z.1 = pa ∧ z.2.2 = x) (Vrf3Event F G))^2
      ≤ (((edgeFibre x.2.2 ell₁).filter (SubEdgeAgrees (aliceSubRow F pa))).card : ℝ) /
          ((grOf x.2.2 ell₁).card * (grOf x.2.2 ell₁).card)
        + 1 / ((grOf x.2.2 ell₁).card : ℝ) := by
  classical
  let μ := dInPlus H k ell₁ ell₂ t s q₀ hq₀ hell₁ β hβ
  let Cnd := fun z : DinSample H k t => alicePacket3 z.1 = pa ∧ z.2.2 = x
  let g : PacketVec V k t →ₗ[ZMod 2] ZMod 2 := (G x).elim 0 extendFun
  let E := FourToOne.TableAgrees (ambientize (aliceSubRow F pa)) g
  have himp (z : DinSample H k t) (hc : Cnd z) (hv : Vrf3Event F G z) : E z.1.2.2 := by
    rcases z with ⟨⟨Es, Us, L⟩, ⟨Q, xb⟩, c⟩
    rcases hc with ⟨hpa, hxb⟩
    change (Es, Us) = pa at hpa
    cases hpa
    cases hxb
    rcases hv with ⟨hle, heq, hne⟩
    change (G xb).map (fun g => g.comp (Submodule.inclusion hle)) = F (Es, Us, L) at heq
    cases hg : G xb with
    | none =>
      rw [hg, Option.map_none] at heq
      exact (hne heq.symm).elim
    | some gb =>
      rw [hg, Option.map_some] at heq
      apply (tableAgrees_ambientize_iff _ _ _).mpr
      refine ⟨gb.comp (Submodule.inclusion hle), heq.symm, ?_⟩
      intro v
      change gb ⟨v, hle v.property⟩ = (Option.elim (G xb) 0 extendFun) v
      rw [hg]
      exact (extendFun_apply gb ⟨v, hle v.property⟩).symm
  have hmass := dinProb_dInPlus_upper_lower H k ell₁ ell₂ t s q₀ hq₀ hell₁ β hβ pa x hx E
  have hbound : dinCond μ Cnd (Vrf3Event F G) ≤ finsetProb (grOf x.2.2 ell₁) E := by
    by_cases hc : dinProb μ Cnd = 0
    · have hz : dinProb μ (fun z => Cnd z ∧ Vrf3Event F G z) = 0 :=
        le_antisymm ((dinProb_mono μ fun z h => h.1).trans hc.le) (dinProb_nonneg _ _)
      rw [dinCond, hz, zero_div]
      exact finsetProb_nonneg _ _
    · have hpos : 0 < dinProb μ Cnd := lt_of_le_of_ne (dinProb_nonneg _ _) (Ne.symm hc)
      rw [dinCond, div_le_iff₀ hpos]
      calc
        _ ≤ dinProb μ (fun z => Cnd z ∧ E z.1.2.2) :=
          dinProb_mono μ fun z hz => ⟨hz.1, himp z hz.1 hz.2⟩
        _ = dinProb μ Cnd * finsetProb (grOf x.2.2 ell₁) E := by
          convert hmass using 1
          apply dinProb_congr
          intro z
          dsimp [Cnd]
          tauto
        _ = _ := mul_comm _ _
  have hN : 0 < (grOf x.2.2 ell₁).card := by
    have h := card_grOf_succ_add_one hx
    have hp : 1 < (2 : ℕ) ^ (ell₁+1) := one_lt_pow₀ (by norm_num) (by omega)
    omega
  have hs := sq_agreeProb_le (aliceSubRow F pa) g hN
  have hprob : finsetProb (grOf x.2.2 ell₁) E =
      FourToOne.finsetProb (grOf x.2.2 ell₁) E := by
    rw [finsetProb_eq_card_div, FourToOne.finsetProb_eq_card_div]
  calc
    _ ≤ finsetProb (grOf x.2.2 ell₁) E ^ 2 := by
      apply pow_le_pow_left₀ (dinCond_nonneg _ _ _) hbound
    _ ≤ _ := by rw [hprob]; exact hs


/-- Two functions of equal total mass differ on any `[0,1]`-valued test by at most their half-L1
distance. -/
theorem sum_mul_le_sum_mul_add_halfL1 {α : Type*} [Fintype α] (p q B : α → ℝ)
    (hmass : ∑ a, p a = ∑ a, q a)
    (hB : ∀ a, 0 ≤ B a ∧ B a ≤ 1) :
    (∑ a, p a * B a) ≤ (∑ a, q a * B a) + halfL1 p q := by
  have hz : ∑ a, (p a - q a) = 0 := by rw [Finset.sum_sub_distrib, hmass, sub_self]
  have hcenter : (∑ a, p a * B a) - ∑ a, q a * B a =
      ∑ a, (p a - q a) * (B a - 1/2) := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ = ∑ a, ((p a - q a) * (B a - 1/2) + (p a - q a) / 2) := by
        apply Finset.sum_congr rfl
        intro a _
        ring
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_div, hz]; ring
  have hb (a : α) : (p a-q a)*(B a-1/2) ≤ |p a-q a|/2 := by
    have ha : |B a-1/2| ≤ (1/2 : ℝ) := abs_le.mpr ⟨by linarith [(hB a).1], by linarith [(hB a).2]⟩
    calc _ ≤ |(p a-q a)*(B a-1/2)| := le_abs_self _
         _ = |p a-q a| * |B a-1/2| := abs_mul _ _
         _ ≤ |p a-q a|/2 := by nlinarith [abs_nonneg (p a-q a)]
  have hsum := Finset.sum_le_sum (fun a (_ : a ∈ (Finset.univ : Finset α)) => hb a)
  rw [← Finset.sum_div] at hsum
  unfold halfL1
  linarith

/-- The weighted Jensen step of Lemma 6.46: the squared conditional probability of `E` is at most
the average, over the fibres of `f`, of the squared conditional probability on each fibre. -/
theorem sq_dinCond_le_sum_fibre_sq {Ω β : Type*} [Fintype Ω] [Fintype β]
    (μ : FDist Ω) (C E : Ω → Prop) (f : Ω → β)
    (hC : 0 < dinProb μ C) :
    dinCond μ C E ^ 2 ≤ ∑ b, dinCond μ C (fun z => f z = b) *
      dinCond μ (fun z => C z ∧ f z = b) E ^ 2 := by
  have hsum : dinCond μ C E = ∑ b, dinCond μ C (fun z => f z = b) *
      dinCond μ (fun z => C z ∧ f z = b) E := by
    simp_rw [← dinCond_chain]
    unfold dinCond
    rw [← Finset.sum_div]
    congr 1
    rw [← dinProb_fiberwise μ (fun z => C z ∧ E z) f]
    apply Finset.sum_congr rfl
    intro b _
    apply dinProb_congr
    intro z
    tauto
  have h := sq_sum_weight_mul_le
    (fun b => dinCond μ C (fun z => f z = b))
    (fun b => dinCond μ (fun z => C z ∧ f z = b) E)
    (fun b => dinCond_nonneg _ _ _)
  rw [← hsum, sum_dinCond_fiberwise μ C f hC, one_mul] at h
  exact h


variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Proposition 6.45 for Bob's upper span: conditioned on Alice's packet `pa` (of positive
probability), the law of Bob's upper span is within half-L1 distance `t^(-1/4)` of the uniform
law on the `(ℓ₁+1)`-dimensional subspaces of `alicePacketSpace pa`. The conditional law includes
the mass of upper spans of deficient rank. -/
theorem halfL1_upperSpanLaw_le {C : ℝ} (P : Condition39 C) {H : Hypergraph3 V}
    [NeZero P.t] [Nonempty (EdgeChoice H P.k)] (hq₀ : P.q₀ ≤ 2*P.ell₁)
    (μ : FDist (DinSample H P.k P.t))
    (hμ : μ = dInPlus H P.k P.ell₁ P.ell₂ P.t P.s P.q₀ hq₀ P.ell₁_pos
      (betaNN P) (betaNN_le_one P)) (pa : AlicePacket3 H P.k P.t)
    (hpa : 0 < dinProb μ (fun z => alicePacket3 z.1 = pa)) :
    halfL1 (fun K => dinCond μ (fun z => alicePacket3 z.1 = pa)
        (fun z => z.2.2.2.2 = K))
      (unifWindowLaw (P.ell₁+1) ⊥ (alicePacketSpace pa))
      ≤ (P.t : ℝ)^(-(1 : ℝ)/4) := by

  classical
  have hℓ : P.ell₁+1 ≤ 2*P.ell₁ := by have := P.ell₁_pos; omega
  let Cnd := fun z : DinSample H P.k P.t => alicePacket3 z.1 = pa
  let qLaw := fun Q : Submodule (ZMod 2) (PacketVec V P.k P.t) =>
    dinCond μ Cnd (fun z => z.2.2.2.2 = Q)
  let u := unifWindowLaw (P.ell₁+1) ⊥ (alicePacketSpace pa)
  let c₀ : ℝ := ((FDist.pi fun _ : Fin P.t => FDist.uniform (EdgeChoice H P.k)).p pa.1 : ℝ)
  have hc₀ : 0 ≤ c₀ := NNReal.coe_nonneg _
  have hmass : dinProb μ Cnd = c₀ * packetAdviceProb P pa (fun _ _ => True) := by
    have h1 : dinProb μ Cnd = dinProb μ (fun z => alicePacket3 z.1 = pa ∧ True) :=
      dinProb_congr _ fun z => ⟨fun h => ⟨h,trivial⟩,fun h => h.1⟩
    rw [h1,hμ,dinProb_dInPlus_eq_packetAdviceProb P hq₀ pa (fun _ => True)]
  have hN : ∀ Q : Submodule (ZMod 2) (PacketVec V P.k P.t),
      dinProb μ (fun z => Cnd z ∧ z.2.2.2.2 = Q) =
        c₀ * packetAdviceProb P pa (fun w A => sigmaSub w.1 P.ell₁ P.s (P.ell₁+1) hℓ A = Q) := by
    intro Q
    rw [hμ,dinProb_dInPlus_eq_packetAdviceProb P hq₀ pa (fun z => z.2.2.2.2 = Q)]
  have hclear : dinProb μ Cnd * halfL1 qLaw u =
      c₀ * ((1/2 : ℝ) * ∑ Q, |packetAdviceProb P pa
          (fun w A => sigmaSub w.1 P.ell₁ P.s (P.ell₁+1) hℓ A = Q) -
        packetAdviceProb P pa (fun _ _ => True) * u Q|) := by
    have hterm : ∀ Q : Submodule (ZMod 2) (PacketVec V P.k P.t),
        dinProb μ Cnd * |qLaw Q - u Q| =
          c₀ * |packetAdviceProb P pa
              (fun w A => sigmaSub w.1 P.ell₁ P.s (P.ell₁+1) hℓ A = Q) -
            packetAdviceProb P pa (fun _ _ => True) * u Q| := by
      intro Q
      rw [show dinProb μ Cnd * |qLaw Q - u Q| = |dinProb μ Cnd * (qLaw Q-u Q)| by
        rw [abs_mul,abs_of_pos hpa]]
      have hcancel : dinProb μ Cnd * qLaw Q =
          dinProb μ (fun z => Cnd z ∧ z.2.2.2.2 = Q) := by
        unfold qLaw dinCond
        rw [←mul_div_assoc]
        exact mul_div_cancel_left₀ _ (ne_of_gt hpa)
      rw [mul_sub,hcancel,hN Q,hmass,mul_assoc,←mul_sub,abs_mul,abs_of_nonneg hc₀]
    unfold halfL1
    rw [←mul_assoc,mul_comm (dinProb μ Cnd) (1/2 : ℝ),mul_assoc,Finset.mul_sum,
      Finset.sum_congr rfl (fun Q _ => hterm Q),←Finset.mul_sum]
    ring
  have hTV : halfL1 qLaw u ≤ (P.t : ℝ)^(-(1 : ℝ)/4) := by
    apply le_of_mul_le_mul_left (a := dinProb μ Cnd) ?_ hpa
    calc _ = c₀ * ((1/2 : ℝ) * ∑ Q, |packetAdviceProb P pa
            (fun w A => sigmaSub w.1 P.ell₁ P.s (P.ell₁+1) hℓ A = Q) -
          packetAdviceProb P pa (fun _ _ => True) * u Q|) := hclear
         _ ≤ c₀ * (packetAdviceProb P pa (fun _ _ => True) * (P.t : ℝ)^(-(1 : ℝ)/4)) :=
           mul_le_mul_of_nonneg_left (halfL1_packetPrefix_cleared_le P (P.ell₁+1) hℓ pa) hc₀
         _ = _ := by rw [hmass]; ring
  exact hTV


/-- The Step-1 bound of Lemma 6.46 on an upper span `K`, capped at one: for `dim K = ℓ + 1` it is
`min 1 (#agreeing edges / N² + 1/N)` with `N` the number of hyperplanes of `K`, and it is `1`
when `K` has deficient rank. -/
def upperEdgeBound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ell : ℕ) (T : SubTable ι) (K : Submodule (ZMod 2) (F2Vec ι)) : ℝ :=
  if Module.finrank (ZMod 2) K = ell+1 then
    min 1 ((((edgeFibre K ell).filter (SubEdgeAgrees T)).card : ℝ) /
      ((grOf K ell).card * (grOf K ell).card) + 1 / ((grOf K ell).card : ℝ))
  else 1

/-- `upperEdgeBound` takes values in `[0, 1]`. -/
theorem upperEdgeBound_mem_Icc {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ell : ℕ) (T : SubTable ι) (K : Submodule (ZMod 2) (F2Vec ι)) :
    0 ≤ upperEdgeBound ell T K ∧ upperEdgeBound ell T K ≤ 1 := by
  unfold upperEdgeBound
  split_ifs <;> constructor <;> try positivity
  · exact min_le_left _ _
  · exact le_rfl

/-- The average of `upperEdgeBound` over a uniform `(ℓ+1)`-dimensional subspace of `W` is at most
the edge-agreement probability on the Grassmann graph of `ℓ`-subspaces of `W` plus the diagonal
term `1/(2^(ℓ+1) - 1)`. -/
theorem sum_unifUpper_mul_upperEdgeBound_le {V : Type*} [Fintype V] [LinearOrder V] {k t : ℕ}
    (W : Submodule (ZMod 2) (PacketVec V k t)) (ell : ℕ) (hell : 1 ≤ ell)
    (T : SubTable (Fin t × VertexIndex V k × VertexIndex V k))
    (hW : (grOf W (ell+1)).Nonempty) :
    (∑ K, unifWindowLaw (ell+1) ⊥ W K * upperEdgeBound ell T K)
      ≤ finsetProb (grEdgeOf W ell) (SubEdgeAgrees T) + 1/((2:ℝ)^(ell+1)-1) := by
  classical
  let M := (grOf W (ell+1)).card
  let N : ℕ := 2^(ell+1)-1
  have h2 : 2 ≤ (2 : ℕ)^(ell+1) := by
    have h := Nat.pow_le_pow_right (n := 2) (by norm_num) (by omega : 1 ≤ ell+1)
    norm_num at h ⊢
    exact h
  have hN : 0 < N := by dsimp [N]; omega
  have hM : 0 < M := Finset.card_pos.mpr hW
  have hNR : (N : ℝ) = (2 : ℝ)^(ell+1)-1 := by
    dsimp [N]
    rw [Nat.cast_sub (by omega)]
    push_cast
    rfl
  have hNcard (K : Submodule (ZMod 2) (PacketVec V k t)) (hK : K ∈ grOf W (ell+1)) :
      (grOf K ell).card = N := by
    have h := card_grOf_succ_add_one (mem_grOf.mp hK).2
    dsimp [N]; omega
  have hwin : (Finset.univ.filter (fun K : Submodule (ZMod 2) (PacketVec V k t) =>
      Module.finrank (ZMod 2) K = ell+1 ∧ ⊥ ≤ K ∧ K ≤ W)) = grOf W (ell+1) := by
    ext K
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, bot_le, grOf]
    tauto
  have hu (K : Submodule (ZMod 2) (PacketVec V k t)) :
      unifWindowLaw (ell+1) ⊥ W K =
        if K ∈ grOf W (ell+1) then (M : ℝ)⁻¹ else 0 := by
    rw [unifWindowLaw_eq_ite, hwin]
  have hbound (K : Submodule (ZMod 2) (PacketVec V k t)) (hK : K ∈ grOf W (ell+1)) :
      upperEdgeBound ell T K ≤
        (((edgeFibre K ell).filter (SubEdgeAgrees T)).card : ℝ)/((N:ℝ)*N) + 1/(N:ℝ) := by
    rw [upperEdgeBound, ite_eq_left (mem_grOf.mp hK).2, hNcard K hK]
    exact min_le_right _ _
  have hsum : (∑ K ∈ grOf W (ell+1), upperEdgeBound ell T K) / (M:ℝ)
      ≤ (((grEdgeOf W ell).filter (SubEdgeAgrees T)).card : ℝ) /
          ((M:ℝ)*((N:ℝ)*N)) + 1/(N:ℝ) := by
    have hs := Finset.sum_le_sum (fun K hK => hbound K hK)
    rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul,
      ← Nat.cast_sum, sum_card_edgeFibre_filter W ell hell] at hs
    apply (div_le_iff₀ (show (0:ℝ)<M by exact_mod_cast hM)).mpr
    refine hs.trans (le_of_eq ?_)
    change _ + (M:ℝ) * (1/(N:ℝ)) = _
    field_simp
  have hleft : (∑ K, unifWindowLaw (ell+1) ⊥ W K * upperEdgeBound ell T K)
      = (∑ K ∈ grOf W (ell+1), upperEdgeBound ell T K)/(M:ℝ) := by
    simp_rw [hu, ite_mul, zero_mul]
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    rw [div_eq_mul_inv, mul_comm]
    simp
  rw [hleft, ← hNR]
  apply hsum.trans
  gcongr ?_ + _
  by_cases he : (grEdgeOf W ell).card = 0
  · have hf : ((grEdgeOf W ell).filter (SubEdgeAgrees T)).card = 0 :=
      Nat.eq_zero_of_le_zero (by simpa [he] using Finset.card_filter_le (grEdgeOf W ell) (SubEdgeAgrees T))
    rw [hf]
    simp [finsetProb_nonneg]
  · have htot := card_grEdgeOf_le W ell hell hNcard
    have heR : (0:ℝ) < ((grEdgeOf W ell).card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero he
    rw [finsetProb_eq_card_div]
    exact div_le_div_of_nonneg_left (by positivity) heR (by exact_mod_cast htot)

/-- Lemma 6.46 Step 2: for a packet `pa` of positive probability, the squared packet verification
probability is at most the edge-agreement probability on the Grassmann graph of
`alicePacketSpace pa`, plus `1/(2^(ℓ₁+1) - 1)` and `t^(-1/4)`. The proof combines Jensen
over Bob's question, Proposition 6.45 for the upper-span law, and the edge count. -/
theorem vrf3AlicePacket_sq_le_edge_add_errors {V : Type*} [Fintype V] [LinearOrder V]
    {C : ℝ} (P : Condition39 C) {H : Hypergraph3 V}
    [NeZero P.t] [Nonempty (EdgeChoice H P.k)] (hq₀ : P.q₀ ≤ 2*P.ell₁)
    (μ : FDist (DinSample H P.k P.t))
    (hμ : μ = dInPlus H P.k P.ell₁ P.ell₂ P.t P.s P.q₀ hq₀ P.ell₁_pos
      (betaNN P) (betaNN_le_one P)) (pa : AlicePacket3 H P.k P.t)
    (hpa : 0 < dinProb μ (fun z => alicePacket3 z.1 = pa))
    (F : AliceTable3 H P.k P.t) (G : BobTable3 V P.k P.t) :
    vrf3AlicePacket μ F G pa ^ 2 ≤
      finsetProb (grEdgeOf (alicePacketSpace pa) P.ell₁) (SubEdgeAgrees (aliceSubRow F pa))
        + 1/((2:ℝ)^(P.ell₁+1)-1) + (P.t:ℝ)^(-(1:ℝ)/4) := by
  classical
  let Cnd := fun z : DinSample H P.k P.t => alicePacket3 z.1 = pa
  let B := upperEdgeBound P.ell₁ (aliceSubRow F pa)
  let p := fun K : Submodule (ZMod 2) (PacketVec V P.k P.t) =>
    dinCond μ Cnd (fun z => z.2.2.2.2 = K)
  let u := unifWindowLaw (P.ell₁+1) ⊥ (alicePacketSpace pa)
  have hdim : P.ell₁+1 ≤ Module.finrank (ZMod 2) (alicePacketSpace pa) := by
    rw [finrank_alicePacketSpace]
    have hkℓ : P.ell₁ ≤ P.k := by exact_mod_cast cond39_ell₁_le_k P
    have hk : 1 ≤ P.k := P.k_pos
    have ht : 1 ≤ P.t := Nat.pos_of_ne_zero (NeZero.ne P.t)
    nlinarith [Nat.one_le_pow 2 P.k hk]
  obtain ⟨L,hL⟩ := Grassmann.zoom_nonempty (ell := P.ell₁+1)
    (Q := (⊥ : Submodule (ZMod 2) (PacketVec V P.k P.t))) (W := alicePacketSpace pa)
    bot_le (by simp) hdim
  have hW : (grOf (alicePacketSpace pa) (P.ell₁+1)).Nonempty :=
    ⟨L.1, mem_grOf.mpr ⟨(Grassmann.mem_zoom.mp hL).2, L.2⟩⟩
  have : Nonempty (GrZoom (PacketVec V P.k P.t) (P.ell₁+1) ⊥ (alicePacketSpace pa)) := ⟨⟨L,hL⟩⟩
  have hsumU : ∑ K, u K = 1 :=
    sum_unifProb_fiberwise (fun L : GrZoom (PacketVec V P.k P.t) (P.ell₁+1) ⊥ (alicePacketSpace pa) =>
      (L.1 : Submodule (ZMod 2) (PacketVec V P.k P.t)))
  have hsumP : ∑ K, p K = 1 := sum_dinCond_fiberwise μ Cnd (fun z => z.2.2.2.2) hpa
  have hlocal (x : BobQ3 V P.k P.t) :
      dinCond μ (fun z => Cnd z ∧ z.2.2 = x) (Vrf3Event F G) ^ 2 ≤ B x.2.2 := by
    have h0 := dinCond_nonneg μ (fun z => Cnd z ∧ z.2.2 = x) (Vrf3Event F G)
    have h1 := dinCond_le_one μ (fun z => Cnd z ∧ z.2.2 = x) (Vrf3Event F G)
    have hsq : dinCond μ (fun z => Cnd z ∧ z.2.2 = x) (Vrf3Event F G) ^ 2 ≤ 1 := by nlinarith
    dsimp [B]
    unfold upperEdgeBound
    split_ifs with hx
    · apply le_min hsq
      rw [hμ]
      exact sq_dinCond_vrf_upper_le H P.k P.ell₁ P.ell₂ P.t P.s P.q₀ hq₀ P.ell₁_pos
        (betaNN P) (betaNN_le_one P) pa x hx F G
    · exact hsq
  have hpush :
      (∑ x : BobQ3 V P.k P.t, dinCond μ Cnd (fun z => z.2.2 = x) * B x.2.2)
        = ∑ K, p K * B K := by
    dsimp [p]
    simp only [dinCond, dinProb_eq_sum, div_mul_eq_mul_div]
    rw [← Finset.sum_div, ← Finset.sum_div]
    congr 1
    simp_rw [Finset.sum_mul, ite_mul, zero_mul]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    by_cases hz : Cnd z <;> simp [hz]
  have hJ := sq_dinCond_le_sum_fibre_sq μ Cnd (Vrf3Event F G) (fun z => z.2.2) hpa
  have hcompare := sum_mul_le_sum_mul_add_halfL1 p u B (hsumP.trans hsumU.symm)
    (fun K => upperEdgeBound_mem_Icc P.ell₁ (aliceSubRow F pa) K)
  have hTV := halfL1_upperSpanLaw_le P hq₀ μ hμ pa hpa
  have hcounts := sum_unifUpper_mul_upperEdgeBound_le (alicePacketSpace pa) P.ell₁ P.ell₁_pos
    (aliceSubRow F pa) hW
  calc
    _ ≤ ∑ x : BobQ3 V P.k P.t, dinCond μ Cnd (fun z => z.2.2 = x) *
        dinCond μ (fun z => Cnd z ∧ z.2.2 = x) (Vrf3Event F G) ^ 2 := hJ
    _ ≤ ∑ x : BobQ3 V P.k P.t, dinCond μ Cnd (fun z => z.2.2 = x) * B x.2.2 :=
      Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hlocal x) (dinCond_nonneg _ _ _))
    _ = ∑ K, p K * B K := hpush
    _ ≤ (∑ K, u K * B K) + halfL1 p u := hcompare
    _ ≤ _ := add_le_add hcounts hTV

/-- The diagonal term `1/(2^(ℓ+1) - 1)` plus an error `ε ≤ 4^(-ℓ²)/2` is at most `2^(-ℓ)`. -/
theorem diagonal_add_error_le_two_rpow_neg {ell : ℕ} (hell : 1 ≤ ell) {ε : ℝ}
    (hε : ε ≤ (4:ℝ)^(-((ell:ℝ)^2))/2) :
    1/((2:ℝ)^(ell+1)-1) + ε ≤ (2:ℝ)^(-(ell:ℝ)) := by
  have hl : (1:ℝ) ≤ (ell:ℝ) := by exact_mod_cast hell
  have h4 : (4:ℝ)^(-((ell:ℝ)^2)) = (2:ℝ)^(-2*(ell:ℝ)^2) := by
    rw [show (4:ℝ) = 2^(2:ℕ) by norm_num, ← Real.rpow_natCast (2:ℝ) 2,
      ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  have hm : (2:ℝ)^(-2*(ell:ℝ)^2) ≤ (2:ℝ)^(-(ell:ℝ)-1) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  rw [Real.rpow_sub (by norm_num), Real.rpow_one] at hm
  rw [h4] at hε
  have hs : ε ≤ (2:ℝ)^(-(ell:ℝ))/4 := by linarith
  have hp : (2:ℝ)^(-(ell:ℝ)) = 1/(2:ℝ)^ell := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
  rw [hp] at hs ⊢
  have hx : (2:ℝ) ≤ (2:ℝ)^ell := by
    calc (2:ℝ) = (2:ℝ)^1 := by norm_num
         _ ≤ (2:ℝ)^ell := pow_le_pow_right₀ (by norm_num) hell
  have hx0 : 0 < (2:ℝ)^ell := by positivity
  have hd : 0 < (2:ℝ)^ell*2-1 := by linarith
  have hdiag : 1/((2:ℝ)^ell*2-1) ≤ 3/(4*(2:ℝ)^ell) := by
    apply (div_le_div_iff₀ hd (by positivity)).mpr
    nlinarith
  rw [pow_succ]
  calc _ ≤ 3/(4*(2:ℝ)^ell) + (1/(2:ℝ)^ell)/4 := add_le_add hdiag hs
       _ = _ := by field_simp; ring

/-- Lemma 6.46 of TR26-179: for every Alice packet `pa`, the squared packet verification
probability minus `2^(-ℓ₁)` is at most the edge-agreement probability of Alice's sub-row on the
Grassmann graph of `alicePacketSpace pa`. Packets of probability zero have verification
probability zero. -/
theorem prob_subEdgeAgrees_ge_vrf_sq_sub {V : Type*} [Fintype V] [LinearOrder V]
    {C : ℝ} (P : Condition39 C) {H : Hypergraph3 V}
    [NeZero P.t] [Nonempty (EdgeChoice H P.k)] (hq₀ : P.q₀ ≤ 2*P.ell₁)
    (μ : FDist (DinSample H P.k P.t))
    (hμ : μ = dInPlus H P.k P.ell₁ P.ell₂ P.t P.s P.q₀ hq₀ P.ell₁_pos
      (betaNN P) (betaNN_le_one P)) (pa : AlicePacket3 H P.k P.t)
    (F : AliceTable3 H P.k P.t) (G : BobTable3 V P.k P.t) :
    vrf3AlicePacket μ F G pa ^ 2 - (2:ℝ)^(-(P.ell₁:ℝ)) ≤
      finsetProb (grEdgeOf (alicePacketSpace pa) P.ell₁) (SubEdgeAgrees (aliceSubRow F pa)) := by
  by_cases hp : dinProb μ (fun z => alicePacket3 z.1 = pa) = 0
  · have hv : vrf3AlicePacket μ F G pa = 0 := by
      unfold vrf3AlicePacket dinCond
      rw [hp, div_zero]
    rw [hv, zero_pow (by norm_num : 2 ≠ 0), zero_sub]
    exact (neg_nonpos.mpr (by positivity)).trans (finsetProb_nonneg _ _)
  have hpa : 0 < dinProb μ (fun z => alicePacket3 z.1 = pa) :=
    lt_of_le_of_ne (dinProb_nonneg _ _) (Ne.symm hp)
  have ht : (P.t:ℝ)^(-(1:ℝ)/4) ≤ (4:ℝ)^(-((P.ell₁:ℝ)^2))/2 := by
    refine le_trans ?_ (Params67.t_rpow_le_half_four_rpow P)
    apply Real.rpow_le_rpow_of_exponent_le
    · exact_mod_cast P.t_pos
    · norm_num
  have herror := diagonal_add_error_le_two_rpow_neg P.ell₁_pos ht
  have h := vrf3AlicePacket_sq_le_edge_add_errors P hq₀ μ hμ pa hpa F G
  linarith

/-- For `q₀ ≥ 18`, a packet verification probability at least `2^(-q₀/3)` gives edge agreement
at least `2^(5-q₀)` (via Lemma 6.46). -/
theorem prob_subEdgeAgrees_ge_of_vrf {V : Type*} [Fintype V] [LinearOrder V]
    {C : ℝ} (P : Condition39 C) {H : Hypergraph3 V}
    [NeZero P.t] [Nonempty (EdgeChoice H P.k)] (hq₀ : P.q₀ ≤ 2*P.ell₁)
    (μ : FDist (DinSample H P.k P.t))
    (hμ : μ = dInPlus H P.k P.ell₁ P.ell₂ P.t P.s P.q₀ hq₀ P.ell₁_pos
      (betaNN P) (betaNN_le_one P)) (pa : AlicePacket3 H P.k P.t)
    (F : AliceTable3 H P.k P.t) (G : BobTable3 V P.k P.t)
    (hq : 18 ≤ P.q₀) (hvrf : (2:ℝ)^(-(P.q₀:ℝ)/3) ≤ vrf3AlicePacket μ F G pa) :
    (2:ℝ)^(5-(P.q₀:ℝ)) ≤
      finsetProb (grEdgeOf (alicePacketSpace pa) P.ell₁) (SubEdgeAgrees (aliceSubRow F pa)) := by
  have hqr : (18:ℝ) ≤ (P.q₀:ℝ) := by exact_mod_cast hq
  have hsquare : (2:ℝ)^(6-(P.q₀:ℝ)) ≤ vrf3AlicePacket μ F G pa ^ 2 := by
    calc
      _ ≤ (2:ℝ)^(-(P.q₀:ℝ)/3 + -(P.q₀:ℝ)/3) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = ((2:ℝ)^(-(P.q₀:ℝ)/3))^2 := by rw [Real.rpow_add (by norm_num), sq]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hvrf 2
  have herr : (2:ℝ)^(-(P.ell₁:ℝ)) ≤ (2:ℝ)^(5-(P.q₀:ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hqell : (P.q₀:ℝ) ≤ (P.ell₁:ℝ) := by exact_mod_cast q₀_le_ell₁ P
    linarith
  have hdouble : (2:ℝ)^(6-(P.q₀:ℝ)) = 2*(2:ℝ)^(5-(P.q₀:ℝ)) := by
    rw [show (6-(P.q₀:ℝ)) = (5-(P.q₀:ℝ))+1 by ring, Real.rpow_add (by norm_num), Real.rpow_one]
    ring
  have h := prob_subEdgeAgrees_ge_vrf_sq_sub P hq₀ μ hμ pa F G
  rw [hdouble] at hsquare
  linarith


namespace Params67

/-- `exp(-ℓ₁²/100)` is at most the Alice-answerable density `2^(-q₀-ℓ₁(q₀+1))` minus any
source-query error `T ≤ 4^(-ℓ₁²)/2`. -/
theorem exp_hundredth_le_answerable_sub_error {C : ℝ} (P : Condition39 C) (T : ℝ)
    (hT : T ≤ (4 : ℝ)^(-((P.ell₁ : ℝ)^2))/2) :
    Real.exp (-(P.ell₁ : ℝ)^2/100) ≤
      (2 : ℝ)^(-(P.q₀ : ℝ)-(P.ell₁ : ℝ)*((P.q₀ : ℝ)+1))-T := by
  have hq1 : (1 : ℝ) ≤ (P.q₀ : ℝ) := by exact_mod_cast P.q₀_pos
  have hq7 : (P.q₀ : ℝ) ≤ (P.q₀ : ℝ)^7 := le_self_pow₀ hq1 (by norm_num)
  have hl := Params67.mul_q₀_pow_seven_le_ell₁ P
  have hℓ : (1600 : ℝ) ≤ (P.ell₁ : ℝ) := by
    have hp : (1 : ℝ) ≤ (P.q₀ : ℝ)^7 := one_le_pow₀ hq1
    linarith
  have hql : 1600*(P.q₀ : ℝ) ≤ (P.ell₁ : ℝ) := by linarith
  have hqlmul : 1600*(P.q₀ : ℝ)*(P.ell₁ : ℝ) ≤ (P.ell₁ : ℝ)^2 := by
    nlinarith [mul_le_mul_of_nonneg_right hql (Nat.cast_nonneg P.ell₁)]
  have hlog : Real.log 2 ≤ (7/10 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hsum : 0 ≤ (P.q₀ : ℝ)+(P.ell₁ : ℝ)*((P.q₀ : ℝ)+1) := by positivity
  have hdouble : 2*Real.exp (-(P.ell₁ : ℝ)^2/100) ≤
      (2 : ℝ)^(-(P.q₀ : ℝ)-(P.ell₁ : ℝ)*((P.q₀ : ℝ)+1)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ)<2)]
    rw [show 2*Real.exp (-(P.ell₁ : ℝ)^2/100) =
      Real.exp (-(P.ell₁ : ℝ)^2/100+Real.log 2) by
      rw [Real.exp_add,Real.exp_log (by norm_num : (0 : ℝ)<2)]; ring]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right hlog hsum]
  have hB : (4 : ℝ)^(-((P.ell₁ : ℝ)^2)) ≤ Real.exp (-(P.ell₁ : ℝ)^2/100) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ)<4),Real.exp_le_exp]
    have hl4 : Real.log 4 = 2*Real.log 2 := by
      rw [show (4 : ℝ)=2^2 by norm_num,Real.log_pow]
      norm_num
    rw [hl4]
    nlinarith [mul_le_mul_of_nonneg_right (show (1/2 : ℝ) ≤ Real.log 2 by
      linarith [Real.log_two_gt_d9]) (sq_nonneg (P.ell₁ : ℝ))]
  have hh : T ≤ Real.exp (-(P.ell₁ : ℝ)^2/100) := by
    have hp : (0 : ℝ) ≤ (4 : ℝ)^(-((P.ell₁ : ℝ)^2)) := by positivity
    linarith
  linarith

/-- The numerical inequality behind Lemma 6.54: `exp(-(29/20)ℓ₁²) + exp(-7ℓ₁²)` is at most
`4^(-ℓ₁²) (exp(-ℓ₁²/100) - t^(-1/8))`. -/
theorem answerableBob_packet_mass_budget {C : ℝ} (P : Condition39 C) :
    Real.exp (-(29/20 : ℝ)*(P.ell₁ : ℝ)^2)+Real.exp (-7*(P.ell₁ : ℝ)^2) ≤
      (4 : ℝ)^(-((P.ell₁ : ℝ)^2)) *
        (Real.exp (-(P.ell₁ : ℝ)^2/100)-(P.t : ℝ)^(-(1 : ℝ)/8)) := by
  have hq : (1 : ℝ) ≤ (P.q₀ : ℝ) := by exact_mod_cast P.q₀_pos
  have hl : (40 : ℝ) ≤ (P.ell₁ : ℝ) := by
    have := C_mul_q₀_le_ell₁ P
    nlinarith [P.hC]
  have hlog : Real.log 2 ≤ (7/10 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hl4 : Real.log 4 = 2*Real.log 2 := by
    rw [show (4 : ℝ)=2^2 by norm_num,Real.log_pow]
    norm_num
  have hB : (4 : ℝ)^(-((P.ell₁ : ℝ)^2)) ≤ Real.exp (-(P.ell₁ : ℝ)^2/100) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ)<4),Real.exp_le_exp,hl4]
    nlinarith [mul_le_mul_of_nonneg_right (show (1/2 : ℝ) ≤ Real.log 2 by
      linarith [Real.log_two_gt_d9]) (sq_nonneg (P.ell₁ : ℝ))]
  have ht : (P.t : ℝ)^(-(1 : ℝ)/8) ≤ Real.exp (-(P.ell₁ : ℝ)^2/100)/2 :=
    (Params67.t_rpow_le_half_four_rpow P).trans (div_le_div_of_nonneg_right hB (by norm_num))
  have hm : Real.exp (-7*(P.ell₁ : ℝ)^2) ≤ Real.exp (-(29/20 : ℝ)*(P.ell₁ : ℝ)^2) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hd : 2*Real.exp (-(29/20 : ℝ)*(P.ell₁ : ℝ)^2) ≤
      (4 : ℝ)^(-((P.ell₁ : ℝ)^2))*Real.exp (-(P.ell₁ : ℝ)^2/100)/2 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ)<2),
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ)<4),← Real.exp_add]
    rw [show 2*Real.exp (-(29/20 : ℝ)*(P.ell₁ : ℝ)^2)*2 =
      Real.exp (-(29/20 : ℝ)*(P.ell₁ : ℝ)^2+2*Real.log 2) by
      rw [Real.exp_add,show 2*Real.log 2=Real.log (4 : ℝ) by linarith,
        Real.exp_log (by norm_num : (0 : ℝ)<4)]; ring]
    rw [Real.exp_le_exp,hl4]
    nlinarith [mul_le_mul_of_nonneg_right hlog (sq_nonneg (P.ell₁ : ℝ))]
  have hh := mul_le_mul_of_nonneg_left ht
    (show (0 : ℝ) ≤ (4 : ℝ)^(-((P.ell₁ : ℝ)^2)) by positivity)
  nlinarith

/-- `exp(-3ℓ₁²) + exp(-7ℓ₁²) ≤ (4^(-ℓ₁²))²/2`. -/
theorem exp_three_add_seven_le_half_sq {C : ℝ} (P : Condition39 C) :
    Real.exp (-3*(P.ell₁ : ℝ)^2) + Real.exp (-7*(P.ell₁ : ℝ)^2) ≤
      ((4 : ℝ)^(-((P.ell₁ : ℝ)^2)))^2/2 := by
  have hq : (1 : ℝ) ≤ (P.q₀ : ℝ) := by exact_mod_cast P.q₀_pos
  have hℓ : (40 : ℝ) ≤ (P.ell₁ : ℝ) := by
    have := C_mul_q₀_le_ell₁ P
    nlinarith [P.hC]
  have hl : Real.log 2 ≤ (7/10 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hlog4 : Real.log 4 = 2*Real.log 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
    ring
  have hmono : Real.exp (-7*(P.ell₁ : ℝ)^2) ≤ Real.exp (-3*(P.ell₁ : ℝ)^2) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hdouble : 2*Real.exp (-3*(P.ell₁ : ℝ)^2) ≤
      ((4 : ℝ)^(-((P.ell₁ : ℝ)^2)))^2/2 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ)<2)]
    have hleft : 2*Real.exp (-3*(P.ell₁ : ℝ)^2)*2 =
        Real.exp (-3*(P.ell₁ : ℝ)^2+2*Real.log 2) := by
      rw [Real.exp_add, show 2*Real.log 2 = Real.log ((2 : ℝ)^2) by
        simpa only [show (2 : ℝ)^2 = 4 by norm_num] using hlog4.symm,
        Real.exp_log (by norm_num : (0 : ℝ)<2^2)]
      ring
    rw [hleft, Real.rpow_def_of_pos (by norm_num : (0 : ℝ)<4),
      ← Real.exp_nat_mul, Real.exp_le_exp, hlog4]
    norm_num only [Nat.cast_ofNat] at *
    nlinarith [mul_le_mul_of_nonneg_right hl (sq_nonneg (P.ell₁ : ℝ))]
  linarith

end Params67

/-- Lemma 6.54 of TR26-179, from Alice-answerability: let the tables be transferable with error
`2^(-q₀)`, let `q₀ ≥ 2`, and let `p` be a packet of positive probability on which a fraction at
least `exp(-ℓ₁²/100)` of the zoom-ins are Alice-answerable. Then a fraction at least
`exp(-(29/20)ℓ₁²)` of the zoom-ins sampled with `p` are Bob-answerable at some critical index.

The proof removes the zoom-ins without the window-mass property (`prob_isSmooth_ge`, mass at
most `t^(-1/8)`) and the unsaturated ones (`prob_satZoomIn_ge`, mass at most `exp(-7ℓ₁²)`), and
applies Lemma 6.51 and Proposition 6.53, in their `q₀ ≥ 2` forms, on each zoom-in fibre. -/
theorem prob_answerableBob_ge_of_answerableAlice {V : Type*} [Fintype V] [LinearOrder V]
    {C : ℝ} (P : Condition39 C) {H : Hypergraph3 V} [NeZero P.t]
    [Nonempty (EdgeChoice H P.k)] (hq₀ : P.q₀ ≤ 2 * P.ell₁)
    (F : AliceTable3 H P.k P.t) (G : BobTable3 V P.k P.t)
    (μ : FDist (DinSample H P.k P.t))
    (hμ : μ = dInPlus H P.k P.ell₁ P.ell₂ P.t P.s P.q₀ hq₀ P.ell₁_pos (betaNN P) (betaNN_le_one P))
    (htr : Transferable3 μ F G ((2 : ℝ) ^ (-(P.q₀ : ℝ))))
    (p : AlicePacket3 H P.k P.t)
    (hp : 0 < dinProb μ (fun z => alicePacket3 z.1 = p))
    (hq2 : 2 ≤ P.q₀)
    (hansA : Real.exp (-(P.ell₁ : ℝ)^2/100) * dinProb μ (fun z => alicePacket3 z.1 = p)
      ≤ dinProb μ (fun z => alicePacket3 z.1 = p
        ∧ AnswerableAlice P.ell₁ P.q₀ F p z.2.1)) :
    Real.exp (-(29/20 : ℝ) * (P.ell₁ : ℝ) ^ 2)
      ≤ dinCond μ (fun z => alicePacket3 z.1 = p)
          (fun z => ∃ c : Fin P.t,
            AnswerableBob P.ell₁ P.s P.q₀ c G (bobPacket3 z.2.2) z.2.1) := by
  classical
  have hsat := prob_satZoomIn_ge P hq₀ μ hμ p hp
  have hsm : 1 - (P.t : ℝ) ^ (-(1 : ℝ) / 8) ≤
      dinCond μ (fun z => alicePacket3 z.1 = p) (fun z => WindowMass P.ell₁ μ p z.2.1) :=
    (prob_isSmooth_ge P hq₀ μ hμ p hp P.t_pos).trans
      (dinCond_mono μ _ (fun z hz => hz.windowMass P μ p z.2.1))
  have ha4pos : (0 : ℝ) < (4 : ℝ) ^ (-((P.ell₁ : ℝ) ^ 2)) := Real.rpow_pos_of_pos (by norm_num) _
  have hea4 := Params67.t_rpow_le_half_four_rpow P
  -- Zoom-ins without the window-mass property have mass at most `t^(-1/8)`.
  have hnotwm : dinProb μ (fun z => alicePacket3 z.1 = p
        ∧ ¬ WindowMass P.ell₁ μ p z.2.1)
      ≤ (P.t : ℝ) ^ (-(1 : ℝ) / 8) * dinProb μ (fun z => alicePacket3 z.1 = p) := by
    have hmul := ProbAux.mul_prob_le_of_le_cond μ hsm
    have hsplit := ProbAux.prob_split_and μ (fun z => alicePacket3 z.1 = p)
      (fun z => WindowMass P.ell₁ μ p z.2.1)
    linarith
  -- Zoom-ins that are Alice-answerable and have the window-mass property.
  have hgood : (Real.exp (-(P.ell₁ : ℝ)^2/100) - (P.t : ℝ) ^ (-(1 : ℝ) / 8))
        * dinProb μ (fun z => alicePacket3 z.1 = p)
      ≤ dinProb μ (fun z => alicePacket3 z.1 = p ∧ AnswerableAlice P.ell₁ P.q₀ F p z.2.1
          ∧ WindowMass P.ell₁ μ p z.2.1) := by
    have hsp := ProbAux.prob_split_and μ
      (fun z => alicePacket3 z.1 = p ∧ AnswerableAlice P.ell₁ P.q₀ F p z.2.1)
      (fun z => WindowMass P.ell₁ μ p z.2.1)
    have hle : dinProb μ (fun z => (alicePacket3 z.1 = p
          ∧ AnswerableAlice P.ell₁ P.q₀ F p z.2.1) ∧ ¬ WindowMass P.ell₁ μ p z.2.1)
        ≤ dinProb μ (fun z => alicePacket3 z.1 = p ∧ ¬ WindowMass P.ell₁ μ p z.2.1) :=
      ProbAux.prob_mono μ fun z hz => ⟨hz.1.1, hz.2⟩
    have hcong : dinProb μ (fun z => (alicePacket3 z.1 = p
          ∧ AnswerableAlice P.ell₁ P.q₀ F p z.2.1) ∧ WindowMass P.ell₁ μ p z.2.1)
        = dinProb μ (fun z => alicePacket3 z.1 = p ∧ AnswerableAlice P.ell₁ P.q₀ F p z.2.1
            ∧ WindowMass P.ell₁ μ p z.2.1) :=
      ProbAux.prob_congr μ fun z =>
        ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩
    rw [hcong] at hsp
    linarith
  -- Zoom-ins that are not `MGr` vertices have mass at most `exp(-7ℓ₁²)`.
  have hnotsat : dinProb μ (fun z => alicePacket3 z.1 = p ∧ ¬ SatZoomIn P.ell₁ P.s P.q₀ z)
      ≤ Real.exp (-7 * (P.ell₁ : ℝ) ^ 2) * dinProb μ (fun z => alicePacket3 z.1 = p) := by
    have hmul := ProbAux.mul_prob_le_of_le_cond μ hsat
    have hsplit := ProbAux.prob_split_and μ (fun z => alicePacket3 z.1 = p)
      (fun z => SatZoomIn P.ell₁ P.s P.q₀ z)
    linarith
  -- Lemma 6.51 on each zoom-in fibre, converted to Bob-answerability by Proposition 6.53 on the
  -- saturated part; the mass of the unsaturated part is subtracted.
  have hfib : (4 : ℝ) ^ (-((P.ell₁ : ℝ) ^ 2))
        * dinProb μ (fun z => alicePacket3 z.1 = p ∧ AnswerableAlice P.ell₁ P.q₀ F p z.2.1
            ∧ WindowMass P.ell₁ μ p z.2.1)
        - dinProb μ (fun z => alicePacket3 z.1 = p ∧ ¬ SatZoomIn P.ell₁ P.s P.q₀ z)
      ≤ dinProb μ (fun z => alicePacket3 z.1 = p
          ∧ ∃ c : Fin P.t, AnswerableBob P.ell₁ P.s P.q₀ c G (bobPacket3 z.2.2) z.2.1) := by
    rw [← ProbAux.prob_fiberwise μ (fun z => alicePacket3 z.1 = p
        ∧ AnswerableAlice P.ell₁ P.q₀ F p z.2.1 ∧ WindowMass P.ell₁ μ p z.2.1)
        (fun z => z.2.1),
      ← ProbAux.prob_fiberwise μ (fun z => alicePacket3 z.1 = p
        ∧ ¬ SatZoomIn P.ell₁ P.s P.q₀ z) (fun z => z.2.1),
      ← ProbAux.prob_fiberwise μ (fun z => alicePacket3 z.1 = p
        ∧ ∃ c : Fin P.t, AnswerableBob P.ell₁ P.s P.q₀ c G (bobPacket3 z.2.2) z.2.1)
        (fun z => z.2.1),
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun Q _ => ?_
    by_cases hQ : AnswerableAlice P.ell₁ P.q₀ F p Q ∧ WindowMass P.ell₁ μ p Q
    · by_cases hpos : 0 < dinProb μ (fun z => alicePacket3 z.1 = p ∧ z.2.1 = Q)
      · have h51 := ProbAux.mul_prob_le_of_le_cond μ
          (prob_preAnswerableBob_ge_of_two_le_q₀ P hq₀ F G μ hμ htr p Q hQ.1 hQ.2 (by omega))
        have hL : dinProb μ (fun z => z.2.1 = Q ∧ (alicePacket3 z.1 = p
              ∧ AnswerableAlice P.ell₁ P.q₀ F p z.2.1 ∧ WindowMass P.ell₁ μ p z.2.1))
            = dinProb μ (fun z => alicePacket3 z.1 = p ∧ z.2.1 = Q) := by
          refine ProbAux.prob_congr μ fun z => ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, ?_, ?_⟩⟩
          · rw [h.2]; exact hQ.1
          · rw [h.2]; exact hQ.2
        have hsp := ProbAux.prob_split_and μ
          (fun z => (alicePacket3 z.1 = p ∧ z.2.1 = Q)
            ∧ PreAnswerableBob P.q₀ μ G p (bobPacket3 z.2.2) z.critical Q)
          (fun z => SatZoomIn P.ell₁ P.s P.q₀ z)
        have hlesat : dinProb μ (fun z => ((alicePacket3 z.1 = p ∧ z.2.1 = Q)
                ∧ PreAnswerableBob P.q₀ μ G p (bobPacket3 z.2.2) z.critical Q)
              ∧ ¬ SatZoomIn P.ell₁ P.s P.q₀ z)
            ≤ dinProb μ (fun z => z.2.1 = Q
              ∧ (alicePacket3 z.1 = p ∧ ¬ SatZoomIn P.ell₁ P.s P.q₀ z)) :=
          ProbAux.prob_mono μ fun z hz => ⟨hz.1.1.2, hz.1.1.1, hz.2⟩
        have hletgt : dinProb μ (fun z => ((alicePacket3 z.1 = p ∧ z.2.1 = Q)
                ∧ PreAnswerableBob P.q₀ μ G p (bobPacket3 z.2.2) z.critical Q)
              ∧ SatZoomIn P.ell₁ P.s P.q₀ z)
            ≤ dinProb μ (fun z => z.2.1 = Q ∧ (alicePacket3 z.1 = p
              ∧ ∃ c : Fin P.t, AnswerableBob P.ell₁ P.s P.q₀ c G (bobPacket3 z.2.2) z.2.1)) := by
          refine ProbAux.prob_mono μ ?_
          rintro z ⟨⟨⟨hz1, hz2⟩, hpre⟩, hsz⟩
          have hc := SatZoomIn.elim hsz
          refine ⟨hz2, hz1, z.critical, ?_⟩
          rw [hz2]
          exact answerableBob_of_preAnswerableBob_of_two_le_q₀ P hq₀ G μ hμ p (bobPacket3 z.2.2) Q z.critical
            (hz2 ▸ hc) hpre (by omega)
        rw [hL]
        linarith
      · rw [not_lt] at hpos
        have h0 : dinProb μ (fun z => z.2.1 = Q ∧ (alicePacket3 z.1 = p
            ∧ AnswerableAlice P.ell₁ P.q₀ F p z.2.1 ∧ WindowMass P.ell₁ μ p z.2.1)) = 0 :=
          le_antisymm
            (le_trans (ProbAux.prob_mono μ fun z hz => ⟨hz.2.1, hz.1⟩) hpos)
            (dinProb_nonneg _ _)
        rw [h0, mul_zero]
        linarith [dinProb_nonneg μ (fun z => z.2.1 = Q
            ∧ (alicePacket3 z.1 = p ∧ ¬ SatZoomIn P.ell₁ P.s P.q₀ z)),
          dinProb_nonneg μ (fun z => z.2.1 = Q ∧ (alicePacket3 z.1 = p
            ∧ ∃ c : Fin P.t, AnswerableBob P.ell₁ P.s P.q₀ c G (bobPacket3 z.2.2) z.2.1))]
    · have h0 : dinProb μ (fun z => z.2.1 = Q ∧ (alicePacket3 z.1 = p
          ∧ AnswerableAlice P.ell₁ P.q₀ F p z.2.1 ∧ WindowMass P.ell₁ μ p z.2.1)) = 0 := by
        rw [ProbAux.prob_congr μ (F := fun _ => False) ?_]
        · rw [ProbAux.prob_eq_sum]; simp
        · refine fun z => ⟨?_, False.elim⟩
          rintro ⟨hz, -, ha, hw⟩
          exact hQ ⟨by rw [← hz]; exact ha, by rw [← hz]; exact hw⟩
      rw [h0, mul_zero]
      linarith [dinProb_nonneg μ (fun z => z.2.1 = Q
          ∧ (alicePacket3 z.1 = p ∧ ¬ SatZoomIn P.ell₁ P.s P.q₀ z)),
        dinProb_nonneg μ (fun z => z.2.1 = Q ∧ (alicePacket3 z.1 = p
          ∧ ∃ c : Fin P.t, AnswerableBob P.ell₁ P.s P.q₀ c G (bobPacket3 z.2.2) z.2.1))]
  -- Divide by the packet probability.
  refine ProbAux.le_cond_of_mul_prob_le μ hp ?_
  have hnum : Real.exp (-(29/20 : ℝ) * (P.ell₁ : ℝ) ^ 2)
      ≤ (4 : ℝ) ^ (-((P.ell₁ : ℝ) ^ 2))
          * (Real.exp (-(P.ell₁ : ℝ)^2/100) - (P.t : ℝ) ^ (-(1 : ℝ) / 8))
        - Real.exp (-7 * (P.ell₁ : ℝ) ^ 2) := by
    have hbudget := Params67.answerableBob_packet_mass_budget P
    linarith only [hbudget]
  have hstep : Real.exp (-(29/20 : ℝ) * (P.ell₁ : ℝ) ^ 2) * dinProb μ (fun z => alicePacket3 z.1 = p)
      ≤ ((4 : ℝ) ^ (-((P.ell₁ : ℝ) ^ 2))
            * (Real.exp (-(P.ell₁ : ℝ)^2/100) - (P.t : ℝ) ^ (-(1 : ℝ) / 8))
          - Real.exp (-7 * (P.ell₁ : ℝ) ^ 2)) * dinProb μ (fun z => alicePacket3 z.1 = p) :=
    mul_le_mul_of_nonneg_right hnum (dinProb_nonneg _ _)
  have hring : ((4 : ℝ) ^ (-((P.ell₁ : ℝ) ^ 2))
          * (Real.exp (-(P.ell₁ : ℝ)^2/100) - (P.t : ℝ) ^ (-(1 : ℝ) / 8))
        - Real.exp (-7 * (P.ell₁ : ℝ) ^ 2)) * dinProb μ (fun z => alicePacket3 z.1 = p)
      = (4 : ℝ) ^ (-((P.ell₁ : ℝ) ^ 2))
          * ((Real.exp (-(P.ell₁ : ℝ)^2/100) - (P.t : ℝ) ^ (-(1 : ℝ) / 8))
            * dinProb μ (fun z => alicePacket3 z.1 = p))
        - Real.exp (-7 * (P.ell₁ : ℝ) ^ 2) * dinProb μ (fun z => alicePacket3 z.1 = p) := by
    ring
  have hmid : (4 : ℝ) ^ (-((P.ell₁ : ℝ) ^ 2))
        * ((Real.exp (-(P.ell₁ : ℝ)^2/100) - (P.t : ℝ) ^ (-(1 : ℝ) / 8))
          * dinProb μ (fun z => alicePacket3 z.1 = p))
      ≤ (4 : ℝ) ^ (-((P.ell₁ : ℝ) ^ 2))
        * dinProb μ (fun z => alicePacket3 z.1 = p ∧ AnswerableAlice P.ell₁ P.q₀ F p z.2.1
            ∧ WindowMass P.ell₁ μ p z.2.1) :=
    mul_le_mul_of_nonneg_left hgood ha4pos.le
  rw [hring] at hstep
  linarith


/-- Lemma 6.54 at a cutoff `r ≤ q₀` of Theorem D.7: if the packet's edge agreement is at least
`2^(3-r) + 3·2^(-q₀)`, the density `exp(-q₀³)` is at most `2^(-513r²)/2`, and the dimension
hypotheses hold, then a fraction at least `exp(-(29/20)ℓ₁²)` of the zoom-ins sampled with `p` are
Bob-answerable at some critical index. -/
theorem prob_answerableBob_ge_of_sharp_cutoff {V : Type*} [Fintype V] [LinearOrder V]
    {C : ℝ} (P : Condition39 C) {H : Hypergraph3 V} [NeZero P.t]
    [Nonempty (EdgeChoice H P.k)] (hq₀ : P.q₀ ≤ 2 * P.ell₁)
    (F : AliceTable3 H P.k P.t) (G : BobTable3 V P.k P.t)
    (μ : FDist (DinSample H P.k P.t))
    (hμ : μ = dInPlus H P.k P.ell₁ P.ell₂ P.t P.s P.q₀ hq₀ P.ell₁_pos (betaNN P) (betaNN_le_one P))
    (htr : Transferable3 μ F G ((2 : ℝ) ^ (-(P.q₀ : ℝ))))
    (p : AlicePacket3 H P.k P.t)
    (hp : 0 < dinProb μ (fun z => alicePacket3 z.1 = p))
    (hq2 : 2 ≤ P.q₀) (r : ℕ) (hrq : r ≤ P.q₀)
    (hdensity : Real.exp (-(P.q₀ : ℝ)^3) ≤ (2 : ℝ)^(-513*(r : ℝ)^2)/2) (hqell : P.q₀ + 1 ≤ P.ell₁)
    (hdim : P.q₀ + P.ell₁ ≤ Module.finrank (ZMod 2) (alicePacketSpace p))
    (h646 : ((2 : ℝ)^(3-(r : ℝ))+3*(2 : ℝ)^(-(P.q₀ : ℝ))) ≤
      finsetProb (grEdgeOf (alicePacketSpace p) P.ell₁) (SubEdgeAgrees (aliceSubRow F p))) :
    Real.exp (-(29/20 : ℝ) * (P.ell₁ : ℝ) ^ 2)
      ≤ dinCond μ (fun z => alicePacket3 z.1 = p)
          (fun z => ∃ c : Fin P.t,
            AnswerableBob P.ell₁ P.s P.q₀ c G (bobPacket3 z.2.2) z.2.1) := by
  apply prob_answerableBob_ge_of_answerableAlice P hq₀ F G μ hμ htr p hp hq2
  have h645 := prob_sourceQuery_ge P hq₀ μ hμ p hp
  have hea4 := Params67.t_rpow_le_half_four_rpow P
  -- Lemma 6.48: Theorem 3.2 gives the Alice-answerable density, transferred to the sampled
  -- source queries by `prob_sourceQuery_ge`.
  have hansA : Real.exp (-(P.ell₁ : ℝ)^2/100) * dinProb μ (fun z => alicePacket3 z.1 = p)
      ≤ dinProb μ (fun z => alicePacket3 z.1 = p
          ∧ AnswerableAlice P.ell₁ P.q₀ F p z.2.1) := by
    apply ProbAux.mul_prob_le_of_le_cond μ
    have hunif := theorem_3_2_answerable_of_sharp_cutoff (alicePacketSpace p) P.ell₁ P.q₀
      r (Real.exp (-((P.q₀ : ℝ)^3))) (aliceSubRow F p)
      P.q₀_pos hrq hdim hqell hdensity h646
    change (2 : ℝ)^(-(P.q₀ : ℝ)-(P.ell₁ : ℝ)*((P.q₀ : ℝ)+1)) ≤
      finsetProb (grOf (alicePacketSpace p) P.q₀) (AnswerableAlice P.ell₁ P.q₀ F p) at hunif
    refine le_trans ?_ (h645 (fun Q => AnswerableAlice P.ell₁ P.q₀ F p Q))
    have ht1 : (1 : ℝ) ≤ (P.t : ℝ) := by exact_mod_cast P.t_pos
    have htq : (P.t : ℝ)^(-(1 : ℝ)/4) ≤
        (4 : ℝ)^(-((P.ell₁ : ℝ)^2))/2 :=
      (Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)).trans hea4
    have harith := Params67.exp_hundredth_le_answerable_sub_error P
      ((P.t : ℝ)^(-(1 : ℝ)/4)) htq
    linarith
  exact hansA

/-- Lemma 6.54 with the weighted degree-one expansion bound: for `ℓ₁ ≥ 9`, if the packet's edge
agreement is at least `weightedOneDecodingEdgeBound ℓ₁ q₀` and the dimension hypotheses hold,
then a fraction at least `exp(-(29/20)ℓ₁²)` of the zoom-ins sampled with `p` are Bob-answerable
at some critical index. -/
theorem prob_answerableBob_ge_of_weighted_one {V : Type*} [Fintype V] [LinearOrder V]
    {C : ℝ} (P : Condition39 C) {H : Hypergraph3 V} [NeZero P.t]
    [Nonempty (EdgeChoice H P.k)] (hq₀ : P.q₀ ≤ 2 * P.ell₁)
    (F : AliceTable3 H P.k P.t) (G : BobTable3 V P.k P.t)
    (μ : FDist (DinSample H P.k P.t))
    (hμ : μ = dInPlus H P.k P.ell₁ P.ell₂ P.t P.s P.q₀ hq₀ P.ell₁_pos (betaNN P) (betaNN_le_one P))
    (htr : Transferable3 μ F G ((2 : ℝ) ^ (-(P.q₀ : ℝ))))
    (p : AlicePacket3 H P.k P.t)
    (hp : 0 < dinProb μ (fun z => alicePacket3 z.1 = p))
    (hq2 : 2 ≤ P.q₀) (hell : 9 ≤ P.ell₁)
    (hnine : P.ell₁+9 ≤ Module.finrank (ZMod 2) (alicePacketSpace p))
    (hqell : P.q₀+1 ≤ P.ell₁)
    (hdim : P.q₀ + P.ell₁ ≤ Module.finrank (ZMod 2) (alicePacketSpace p))
    (h646 : weightedOneDecodingEdgeBound P.ell₁ P.q₀ ≤
      finsetProb (grEdgeOf (alicePacketSpace p) P.ell₁) (SubEdgeAgrees (aliceSubRow F p))) :
    Real.exp (-(29/20 : ℝ) * (P.ell₁ : ℝ) ^ 2)
      ≤ dinCond μ (fun z => alicePacket3 z.1 = p)
          (fun z => ∃ c : Fin P.t,
            AnswerableBob P.ell₁ P.s P.q₀ c G (bobPacket3 z.2.2) z.2.1) := by
  apply prob_answerableBob_ge_of_answerableAlice P hq₀ F G μ hμ htr p hp (by omega)
  have h645 := prob_sourceQuery_ge P hq₀ μ hμ p hp
  have hea4 := Params67.t_rpow_le_half_four_rpow P
  -- Lemma 6.48: Theorem 3.2 gives the Alice-answerable density, transferred to the sampled
  -- source queries by `prob_sourceQuery_ge`.
  have hansA : Real.exp (-(P.ell₁ : ℝ)^2/100) * dinProb μ (fun z => alicePacket3 z.1 = p)
      ≤ dinProb μ (fun z => alicePacket3 z.1 = p
          ∧ AnswerableAlice P.ell₁ P.q₀ F p z.2.1) := by
    apply ProbAux.mul_prob_le_of_le_cond μ
    have hunif := theorem_3_2_answerable_of_weighted_one (alicePacketSpace p) P.ell₁ P.q₀
      (Real.exp (-((P.q₀ : ℝ)^3))) (aliceSubRow F p)
      hell hnine (by omega) hdim hqell (DecodingCutoff.weighted_one_density hq2) h646
    change (2 : ℝ)^(-(P.q₀ : ℝ)-(P.ell₁ : ℝ)*((P.q₀ : ℝ)+1)) ≤
      finsetProb (grOf (alicePacketSpace p) P.q₀) (AnswerableAlice P.ell₁ P.q₀ F p) at hunif
    refine le_trans ?_ (h645 (fun Q => AnswerableAlice P.ell₁ P.q₀ F p Q))
    have ht1 : (1 : ℝ) ≤ (P.t : ℝ) := by exact_mod_cast P.t_pos
    have htq : (P.t : ℝ)^(-(1 : ℝ)/4) ≤
        (4 : ℝ)^(-((P.ell₁ : ℝ)^2))/2 :=
      (Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)).trans hea4
    have harith := Params67.exp_hundredth_le_answerable_sub_error P
      ((P.t : ℝ)^(-(1 : ℝ)/4)) htq
    linarith
  exact hansA

/-- Lemma 6.54 at spectral cutoff `r`: for `q₀ ≥ 4`, `0 < r ≤ q₀`, density `exp(-q₀³)` at most
`2^(-A r²)/2` with `spectralDensityBound r ≤ A`, and edge agreement at least
`spectralDecodingEdgeBound ℓ₁ q₀ r`, a fraction at least `exp(-(29/20)ℓ₁²)` of the zoom-ins
sampled with `p` are Bob-answerable at some critical index. -/
theorem prob_answerableBob_ge_of_spectral_cutoff {A : ℝ} {r : ℕ} (hA : spectralDensityBound r ≤ A) {V : Type*} [Fintype V] [LinearOrder V]
    {C : ℝ} (P : Condition39 C) {H : Hypergraph3 V} [NeZero P.t]
    [Nonempty (EdgeChoice H P.k)] (hq₀ : P.q₀ ≤ 2 * P.ell₁)
    (F : AliceTable3 H P.k P.t) (G : BobTable3 V P.k P.t)
    (μ : FDist (DinSample H P.k P.t))
    (hμ : μ = dInPlus H P.k P.ell₁ P.ell₂ P.t P.s P.q₀ hq₀ P.ell₁_pos (betaNN P) (betaNN_le_one P))
    (htr : Transferable3 μ F G ((2 : ℝ) ^ (-(P.q₀ : ℝ))))
    (p : AlicePacket3 H P.k P.t)
    (hp : 0 < dinProb μ (fun z => alicePacket3 z.1 = p))
    (hq4 : 4 ≤ P.q₀) (hrpos : 0 < r) (hrq : r ≤ P.q₀)
    (hdensity : Real.exp (-(P.q₀ : ℝ)^3) ≤ (2 : ℝ)^(-A*(r : ℝ)^2)/2) (hqell : P.q₀ + 1 ≤ P.ell₁)
    (hdim : P.q₀ + P.ell₁ ≤ Module.finrank (ZMod 2) (alicePacketSpace p))
    (h646 : spectralDecodingEdgeBound P.ell₁ P.q₀ r ≤
      finsetProb (grEdgeOf (alicePacketSpace p) P.ell₁) (SubEdgeAgrees (aliceSubRow F p))) :
    Real.exp (-(29/20 : ℝ) * (P.ell₁ : ℝ) ^ 2)
      ≤ dinCond μ (fun z => alicePacket3 z.1 = p)
          (fun z => ∃ c : Fin P.t,
            AnswerableBob P.ell₁ P.s P.q₀ c G (bobPacket3 z.2.2) z.2.1) := by
  apply prob_answerableBob_ge_of_answerableAlice P hq₀ F G μ hμ htr p hp (by omega)
  have h645 := prob_sourceQuery_ge P hq₀ μ hμ p hp
  have hea4 := Params67.t_rpow_le_half_four_rpow P
  -- Lemma 6.48: Theorem 3.2 gives the Alice-answerable density, transferred to the sampled
  -- source queries by `prob_sourceQuery_ge`.
  have hansA : Real.exp (-(P.ell₁ : ℝ)^2/100) * dinProb μ (fun z => alicePacket3 z.1 = p)
      ≤ dinProb μ (fun z => alicePacket3 z.1 = p
          ∧ AnswerableAlice P.ell₁ P.q₀ F p z.2.1) := by
    apply ProbAux.mul_prob_le_of_le_cond μ
    have hunif := theorem_3_2_answerable_of_spectral_cutoff (r := r) hA (alicePacketSpace p) P.ell₁ P.q₀
      (Real.exp (-((P.q₀ : ℝ)^3))) (aliceSubRow F p)
      hq4 hrpos hrq hdim hqell hdensity h646
    change (2 : ℝ)^(-(P.q₀ : ℝ)-(P.ell₁ : ℝ)*((P.q₀ : ℝ)+1)) ≤
      finsetProb (grOf (alicePacketSpace p) P.q₀) (AnswerableAlice P.ell₁ P.q₀ F p) at hunif
    refine le_trans ?_ (h645 (fun Q => AnswerableAlice P.ell₁ P.q₀ F p Q))
    have ht1 : (1 : ℝ) ≤ (P.t : ℝ) := by exact_mod_cast P.t_pos
    have htq : (P.t : ℝ)^(-(1 : ℝ)/4) ≤
        (4 : ℝ)^(-((P.ell₁ : ℝ)^2))/2 :=
      (Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)).trans hea4
    have harith := Params67.exp_hundredth_le_answerable_sub_error P
      ((P.t : ℝ)^(-(1 : ℝ)/4)) htq
    linarith
  exact hansA


/-- `prob_answerableBob_ge_of_sharp_cutoff` with the edge hypothesis `2^(5-r)`, which implies
`2^(3-r) + 3·2^(-q₀)`. -/
theorem prob_answerableBob_ge_of_cutoff {V : Type*} [Fintype V] [LinearOrder V]
    {C : ℝ} (P : Condition39 C) {H : Hypergraph3 V} [NeZero P.t]
    [Nonempty (EdgeChoice H P.k)] (hq₀ : P.q₀ ≤ 2 * P.ell₁)
    (F : AliceTable3 H P.k P.t) (G : BobTable3 V P.k P.t)
    (μ : FDist (DinSample H P.k P.t))
    (hμ : μ = dInPlus H P.k P.ell₁ P.ell₂ P.t P.s P.q₀ hq₀ P.ell₁_pos (betaNN P) (betaNN_le_one P))
    (htr : Transferable3 μ F G ((2 : ℝ) ^ (-(P.q₀ : ℝ))))
    (p : AlicePacket3 H P.k P.t)
    (hp : 0 < dinProb μ (fun z => alicePacket3 z.1 = p))
    (hq2 : 2 ≤ P.q₀) (r : ℕ) (hrq : r ≤ P.q₀)
    (hdensity : Real.exp (-(P.q₀ : ℝ)^3) ≤ (2 : ℝ)^(-513*(r : ℝ)^2)/2) (hqell : P.q₀ + 1 ≤ P.ell₁)
    (hdim : P.q₀ + P.ell₁ ≤ Module.finrank (ZMod 2) (alicePacketSpace p))
    (h646 : (2 : ℝ)^(5-(r : ℝ)) ≤
      finsetProb (grEdgeOf (alicePacketSpace p) P.ell₁) (SubEdgeAgrees (aliceSubRow F p))) :
    Real.exp (-(29/20 : ℝ) * (P.ell₁ : ℝ) ^ 2)
      ≤ dinCond μ (fun z => alicePacket3 z.1 = p)
          (fun z => ∃ c : Fin P.t,
            AnswerableBob P.ell₁ P.s P.q₀ c G (bobPacket3 z.2.2) z.2.1) := by
  exact prob_answerableBob_ge_of_sharp_cutoff P hq₀ F G μ hμ htr p hp hq2 r hrq hdensity
    hqell hdim ((two_rpow_sharp_cutoff_budget hrq).trans h646)

/-- Lemma 6.54 of TR26-179 for `q₀ ≥ 40`: if `q₀ + 1 ≤ ℓ₁`, a packet `p` of positive probability
has `q₀ + ℓ₁ ≤ dim (alicePacketSpace p)` and verification probability at least `2^(-q₀/40-2)`,
then a fraction at least `exp(-(29/20)ℓ₁²)` of the zoom-ins sampled with `p` are Bob-answerable at
some critical index. The cutoff is `r = ⌊q₀/20⌋ + 11`. -/
theorem prob_answerableBob_ge {C : ℝ} (P : Condition39 C) {H : Hypergraph3 V} [NeZero P.t]
    [Nonempty (EdgeChoice H P.k)] (hq₀ : P.q₀ ≤ 2 * P.ell₁)
    (F : AliceTable3 H P.k P.t) (G : BobTable3 V P.k P.t)
    (μ : FDist (DinSample H P.k P.t))
    (hμ : μ = dInPlus H P.k P.ell₁ P.ell₂ P.t P.s P.q₀ hq₀ P.ell₁_pos (betaNN P) (betaNN_le_one P))
    (htr : Transferable3 μ F G ((2 : ℝ) ^ (-(P.q₀ : ℝ))))
    (p : AlicePacket3 H P.k P.t)
    (hp : 0 < dinProb μ (fun z => alicePacket3 z.1 = p))
    (hq40 : 40 ≤ P.q₀) (hqell : P.q₀ + 1 ≤ P.ell₁)
    (hdim : P.q₀ + P.ell₁ ≤ Module.finrank (ZMod 2) (alicePacketSpace p))
    (hvrf : (2 : ℝ) ^ (-(P.q₀ : ℝ) / 40-2) ≤ vrf3AlicePacket μ F G p) :
    Real.exp (-(29/20 : ℝ) * (P.ell₁ : ℝ) ^ 2)
      ≤ dinCond μ (fun z => alicePacket3 z.1 = p)
          (fun z => ∃ c : Fin P.t,
            AnswerableBob P.ell₁ P.s P.q₀ c G (bobPacket3 z.2.2) z.2.1) := by
  classical
  have h646 : (2 : ℝ)^(5-((P.q₀/20+11 : ℕ) : ℝ)) ≤
      finsetProb (grEdgeOf (alicePacketSpace p) P.ell₁)
        (SubEdgeAgrees (aliceSubRow F p)) := by
    have hsquare := pow_le_pow_left₀ (by positivity :
      (0 : ℝ) ≤ (2 : ℝ)^(-(P.q₀ : ℝ)/40-2)) hvrf 2
    exact (DecodingCutoff.edge_budget hq40 (q₀_le_ell₁ P)).trans
      ((sub_le_sub_right hsquare _).trans
        (prob_subEdgeAgrees_ge_vrf_sq_sub P hq₀ μ hμ p F G))
  exact prob_answerableBob_ge_of_cutoff P hq₀ F G μ hμ htr p hp (by omega)
    (P.q₀/20+11) (DecodingCutoff.le_zoom hq40) (DecodingCutoff.threshold_le hq40)
    hqell hdim h646


namespace Params67
variable {C : ℝ} (P : Condition39 C)


/-- `2^(-q₀/40) ≤ δ`, from Table 1's constraint `q₀ ≥ C log₂(1/δ)` with `C ≥ 40`. -/
theorem two_rpow_neg_q₀_div_forty_le_delta {C : ℝ} (P : Condition39 C) :
    (2 : ℝ)^(-(P.q₀ : ℝ)/40) ≤ P.δ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hi : (1 : ℝ) ≤ 1/P.δ :=
    (le_div_iff₀ P.δ_pos).mpr (by simpa using P.δ_lt_one.le)
  have hb0 : 0 ≤ Real.logb 2 (1/P.δ) :=
    div_nonneg (Real.log_nonneg hi) hlog2.le
  have hb : 40*Real.logb 2 (1/P.δ) ≤ (P.q₀ : ℝ) :=
    (mul_le_mul_of_nonneg_right P.hC hb0).trans P.q₀_ge
  rw [Real.logb,show 40*(Real.log (1/P.δ)/Real.log 2) =
      40*Real.log (1/P.δ)/Real.log 2 by ring,
    div_le_iff₀ hlog2,Real.log_div one_ne_zero (ne_of_gt P.δ_pos),Real.log_one] at hb
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ)<2)]
  have h := Real.exp_le_exp.mpr
    (show Real.log 2 * (-(P.q₀ : ℝ)/40) ≤ Real.log P.δ by linarith)
  rwa [Real.exp_log P.δ_pos] at h


/-- For `q₀ < 40`, `δ ≥ 61/120`. -/
theorem delta_ge_of_q₀_lt_forty {C : ℝ} (P : Condition39 C) (hq : P.q₀ < 40) :
    (61/120 : ℝ) ≤ P.δ := by
  have hqR : (P.q₀ : ℝ) ≤ 39 := by exact_mod_cast (show P.q₀ ≤ 39 by omega)
  have hlog : (2/3 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogpos : 0 ≤ Real.log 2 := by linarith
  have hx : (1/60 : ℝ) ≤ Real.log 2*(1-(P.q₀ : ℝ)/40) := by
    have hh := mul_le_mul_of_nonneg_left
      (show (1/40 : ℝ) ≤ 1-(P.q₀ : ℝ)/40 by linarith) hlogpos
    nlinarith
  have he := Real.add_one_le_exp (Real.log 2*(1-(P.q₀ : ℝ)/40))
  have heq : Real.exp (Real.log 2*(1-(P.q₀ : ℝ)/40)) =
      2*(2 : ℝ)^(-(P.q₀ : ℝ)/40) := by
    rw [show Real.log 2*(1-(P.q₀ : ℝ)/40)=
      Real.log 2+Real.log 2*(-(P.q₀ : ℝ)/40) by ring,Real.exp_add,
      Real.exp_log (by norm_num : (0 : ℝ)<2),
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ)<2)]
  rw [heq] at he
  have hd := Params67.two_rpow_neg_q₀_div_forty_le_delta P
  linarith

/-- For `q ≥ 26`, the pruning loss `2·2^(-q)` is at most `1/1024`. -/
theorem pruning_loss_le_one_div_1024 {q : ℕ} (hq : 26 ≤ q) :
    2*(2 : ℝ)^(-(q : ℝ)) ≤ (1/1024 : ℝ) := by
  have hh : (2 : ℝ)^(-(q : ℝ)) ≤ (2 : ℝ)^(-(11 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
      have hqR : (26 : ℝ) ≤ q := by exact_mod_cast hq
      linarith)
  norm_num [Real.rpow_neg (by norm_num : (0 : ℝ)≤2)] at hh ⊢
  linarith

/-- `exp(-(3/2)ℓ₁²) ≤ (1/512)·exp(-(29/20)ℓ₁²)`. -/
theorem exp_threeHalves_le_fixed_packet_mass {C : ℝ} (P : Condition39 C) :
    Real.exp (-(3/2 : ℝ)*(P.ell₁ : ℝ)^2) ≤
      (1/512 : ℝ)*Real.exp (-(29/20 : ℝ)*(P.ell₁ : ℝ)^2) := by
  have hq1 : (1 : ℝ) ≤ (P.q₀ : ℝ) := by exact_mod_cast P.q₀_pos
  have hpow : (1 : ℝ) ≤ (P.q₀ : ℝ)^7 := one_le_pow₀ hq1
  have hl : (1600 : ℝ) ≤ (P.ell₁ : ℝ) := by linarith [Params67.mul_q₀_pow_seven_le_ell₁ P]
  let e : ℝ := (P.ell₁ : ℝ)^2/20
  have he : 511 ≤ e := by dsimp [e]; nlinarith
  have heexp : (512 : ℝ) ≤ Real.exp e := by linarith [Real.add_one_le_exp e]
  have hm : 512*Real.exp (-(3/2 : ℝ)*(P.ell₁ : ℝ)^2) ≤
      Real.exp (-(29/20 : ℝ)*(P.ell₁ : ℝ)^2) := by
    calc
      _ ≤ Real.exp e*Real.exp (-(3/2 : ℝ)*(P.ell₁ : ℝ)^2) :=
        mul_le_mul_of_nonneg_right heexp (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; dsimp [e]; ring
  linarith

/-- The packet threshold `2^(-q₀/40-2)` is at most `δ/4`. -/
theorem two_rpow_packet_le_delta_quarter {C : ℝ} (P : Condition39 C) :
    (2 : ℝ)^(-(P.q₀ : ℝ)/40-2) ≤ P.δ/4 := by
  have he : (2 : ℝ)^(-(P.q₀ : ℝ)/40-2) =
      (2 : ℝ)^(-(P.q₀ : ℝ)/40)/4 := by
    rw [Real.rpow_sub (by norm_num)]
    norm_num
  rw [he]
  exact div_le_div_of_nonneg_right (two_rpow_neg_q₀_div_forty_le_delta P) (by norm_num)

/-- `exp(-q₀/40) ≤ δ`, from Table 1's constraint `q₀ ≥ C log₂(1/δ)` with `C ≥ 40`. -/
theorem exp_neg_q₀_div_forty_le_delta : Real.exp (-(P.q₀:ℝ)/40) ≤ P.δ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hi : (1:ℝ) ≤ 1/P.δ := (le_div_iff₀ P.δ_pos).mpr (by simpa using P.δ_lt_one.le)
  have hb0 : 0 ≤ Real.logb 2 (1/P.δ) := div_nonneg (Real.log_nonneg hi) hlog2.le
  have hb : 40*Real.logb 2 (1/P.δ) ≤ (P.q₀:ℝ) :=
    (mul_le_mul_of_nonneg_right P.hC hb0).trans P.q₀_ge
  rw [Real.logb, show 40*(Real.log (1/P.δ)/Real.log 2) =
      40*Real.log (1/P.δ)/Real.log 2 by ring,
    div_le_iff₀ hlog2, Real.log_div one_ne_zero (ne_of_gt P.δ_pos), Real.log_one] at hb
  have hq : (0:ℝ) ≤ (P.q₀:ℝ) := Nat.cast_nonneg _
  have hmul : (P.q₀:ℝ)*Real.log 2 ≤ (P.q₀:ℝ) := by nlinarith
  have hlog : -(P.q₀:ℝ)/40 ≤ Real.log P.δ := by linarith
  have he := Real.exp_le_exp.mpr hlog
  rwa [Real.exp_log P.δ_pos] at he

/-- For `q₀ ≥ 356`, the packet threshold `2^(-q₀/3)` is at most `δ/4`. -/
theorem two_rpow_neg_q₀_third_le_delta_quarter (hq : 356 ≤ P.q₀) :
    (2:ℝ)^(-(P.q₀:ℝ)/3) ≤ P.δ/4 := by
  have hqr : (356:ℝ) ≤ (P.q₀:ℝ) := by exact_mod_cast hq
  let e : ℝ := (P.q₀:ℝ)*Real.log 2/3 - (P.q₀:ℝ)/40
  have he : 3 ≤ e := by
    dsimp [e]
    have hl : (1/2:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith
  have hex : 4 ≤ Real.exp e := by linarith [Real.add_one_le_exp e]
  have hm : 4*(2:ℝ)^(-(P.q₀:ℝ)/3) ≤ Real.exp (-(P.q₀:ℝ)/40) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    calc
      _ ≤ Real.exp e * Real.exp (Real.log 2 * (-(P.q₀:ℝ)/3)) :=
        mul_le_mul_of_nonneg_right hex (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; dsimp [e]; ring
  have h := hm.trans (exp_neg_q₀_div_forty_le_delta P)
  linarith

/-- For `q₀ ≥ 40`, `exp(-(3/2)ℓ₁²) ≤ (δ/4)·exp(-(29/20)ℓ₁²)`. -/
theorem exp_threeHalves_le_delta_quarter_mul_exp_twentyNineTwentieths (hq : 40 ≤ P.q₀) :
    Real.exp (-(3/2 : ℝ)*(P.ell₁:ℝ)^2) ≤ (P.δ/4)*Real.exp (-(29/20 : ℝ)*(P.ell₁:ℝ)^2) := by
  have hqr : (40:ℝ) ≤ (P.q₀:ℝ) := by exact_mod_cast hq
  have hqell : (P.q₀:ℝ) ≤ (P.ell₁:ℝ) := by exact_mod_cast q₀_le_ell₁ P
  let e : ℝ := (P.ell₁:ℝ)^2/20 - (P.q₀:ℝ)/40
  have he : 3 ≤ e := by dsimp [e]; nlinarith
  have hex : 4 ≤ Real.exp e := by linarith [Real.add_one_le_exp e]
  have hm : 4*Real.exp (-(3/2 : ℝ)*(P.ell₁:ℝ)^2) ≤
      Real.exp (-(P.q₀:ℝ)/40)*Real.exp (-(29/20 : ℝ)*(P.ell₁:ℝ)^2) := by
    calc
      _ ≤ Real.exp e * Real.exp (-(3/2 : ℝ)*(P.ell₁:ℝ)^2) :=
        mul_le_mul_of_nonneg_right hex (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [e]; ring
  have hδ := mul_le_mul_of_nonneg_right (exp_neg_q₀_div_forty_le_delta P)
    (Real.exp_pos (-(29/20 : ℝ)*(P.ell₁:ℝ)^2)).le
  linarith
end Params67
/-- Equation (6.23) of TR26-179 at a cutoff `r ≤ q₀` of Theorem D.7: if `a + θ` is at most the
verification probability, `θ ≥ 0`, and `θ² - 2^(-ℓ₁) ≥ 2^(3-r) + 3·2^(-q₀)`, then the
probability that Bob's zoom-in is answerable at some critical index is at least
`a·exp(-(29/20)ℓ₁²)`. Packets with verification probability at least `θ` have total probability
at least `a`; on each of them Lemma 6.46 gives the edge agreement and Lemma 6.54 the
answerability. -/
theorem prob_answerableBob_global_ge_of_sharp_cutoff {V : Type*} [Fintype V] [LinearOrder V]
    {C : ℝ} (P : Condition39 C) {H : Hypergraph3 V} [NeZero P.t]
    [Nonempty (EdgeChoice H P.k)] (hq₀ : P.q₀ ≤ 2*P.ell₁)
    (F : AliceTable3 H P.k P.t) (G : BobTable3 V P.k P.t)
    (μ : FDist (DinSample H P.k P.t))
    (hμ : μ = dInPlus H P.k P.ell₁ P.ell₂ P.t P.s P.q₀ hq₀ P.ell₁_pos
      (betaNN P) (betaNN_le_one P))
    (htr : Transferable3 μ F G ((2:ℝ)^(-(P.q₀:ℝ))))
    (hq2 : 2 ≤ P.q₀) (r : ℕ) (hrq : r ≤ P.q₀)
    (hdensity : Real.exp (-(P.q₀ : ℝ)^3) ≤ (2 : ℝ)^(-513*(r : ℝ)^2)/2)
    (θ a : ℝ) (hθ : 0 ≤ θ)
    (hedge : ((2 : ℝ)^(3-(r : ℝ))+3*(2 : ℝ)^(-(P.q₀ : ℝ))) ≤ θ^2-(2 : ℝ)^(-(P.ell₁ : ℝ)))
    (hwin : a+θ ≤ vrf3 μ F G) :
    a*Real.exp (-(29/20 : ℝ)*(P.ell₁:ℝ)^2) ≤ dinProb μ (fun z => ∃ c : Fin P.t,
      AnswerableBob P.ell₁ P.s P.q₀ c G (bobPacket3 z.2.2) z.2.1) := by
  classical
  let good : AlicePacket3 H P.k P.t → Prop := fun pa =>
    θ ≤ vrf3AlicePacket μ F G pa
  let Ans := fun z : DinSample H P.k P.t => ∃ c : Fin P.t,
    AnswerableBob P.ell₁ P.s P.q₀ c G (bobPacket3 z.2.2) z.2.1
  let γ := Real.exp (-(29/20 : ℝ)*(P.ell₁:ℝ)^2)
  have htrue : dinProb μ (fun _ => True) = 1 := by
    rw [dinProb_eq_sum]
    simp only [ite_true, ← NNReal.coe_sum, μ.mass_one, NNReal.coe_one]
  have hcond (E : DinSample H P.k P.t → Prop) :
      dinCond μ (fun _ => True) E = dinProb μ E := by
    unfold dinCond
    simp only [true_and, htrue, div_one]
  have hm := sub_le_dinCond_fiber_threshold μ (fun _ => True) (Vrf3Event F G)
    (fun z => alicePacket3 z.1) (a := a+θ) (θ := θ) hθ
    (by rw [htrue]; norm_num) (by rw [hcond]; exact hwin)
  simp only [hcond,true_and,add_sub_cancel_right] at hm
  have hgood : a ≤ dinProb μ (fun z => good (alicePacket3 z.1)) := hm
  have hqell : P.q₀+1 ≤ P.ell₁ := by
    have hqpos : (1:ℝ) ≤ (P.q₀:ℝ) := by exact_mod_cast P.q₀_pos
    have hcq := C_mul_q₀_le_ell₁ P
    have h40q := mul_le_mul_of_nonneg_right P.hC (show 0 ≤ (P.q₀:ℝ) by positivity)
    have hr : (P.q₀:ℝ)+1 ≤ (P.ell₁:ℝ) := by nlinarith
    exact_mod_cast hr
  have hdim (pa : AlicePacket3 H P.k P.t) :
      P.q₀+P.ell₁ ≤ Module.finrank (ZMod 2) (alicePacketSpace pa) := by
    rw [finrank_alicePacketSpace]
    have hkℓ : P.ell₁ ≤ P.k := by exact_mod_cast cond39_ell₁_le_k P
    have hk : 1 ≤ P.k := P.k_pos
    have ht : 1 ≤ P.t := Nat.pos_of_ne_zero (NeZero.ne P.t)
    nlinarith [Nat.one_le_pow 2 P.k hk]
  have hpoint (pa : AlicePacket3 H P.k P.t) :
      (if good pa then γ * dinProb μ (fun z => alicePacket3 z.1 = pa) else 0)
        ≤ dinProb μ (fun z => Ans z ∧ alicePacket3 z.1 = pa) := by
    by_cases hg : good pa
    · rw [ite_eq_left hg]
      by_cases hp : 0 < dinProb μ (fun z => alicePacket3 z.1 = pa)
      · have h := ProbAux.mul_prob_le_of_le_cond μ
          (prob_answerableBob_ge_of_sharp_cutoff P hq₀ F G μ hμ htr pa hp hq2 r hrq hdensity hqell (hdim pa) (by
            have hsquare := pow_le_pow_left₀ hθ hg 2
            exact hedge.trans ((sub_le_sub_right hsquare _).trans
              (prob_subEdgeAgrees_ge_vrf_sq_sub P hq₀ μ hμ pa F G))))
        exact h.trans_eq (dinProb_congr μ (fun z => and_comm))
      · have hz : dinProb μ (fun z => alicePacket3 z.1 = pa) = 0 :=
          le_antisymm (le_of_not_gt hp) (dinProb_nonneg _ _)
        rw [hz, mul_zero]
        exact dinProb_nonneg _ _
    · rw [ite_eq_right hg]
      exact dinProb_nonneg _ _
  have hs := Finset.sum_le_sum (fun pa (_ : pa ∈ Finset.univ) => hpoint pa)
  rw [← Finset.sum_filter, ← Finset.mul_sum, dinProb_fiberwise] at hs
  have hfold : (∑ pa ∈ Finset.univ.filter good, dinProb μ (fun z => alicePacket3 z.1 = pa))
      = dinProb μ (fun z => good (alicePacket3 z.1)) := by
    have h := dinProb_fiberwise_filter μ (fun _ => True) (fun z => alicePacket3 z.1) good
    simpa only [true_and] using h
  rw [hfold] at hs
  calc
    _ ≤ dinProb μ (fun z => good (alicePacket3 z.1))*γ :=
      mul_le_mul_of_nonneg_right hgood (Real.exp_pos _).le
    _ = γ*dinProb μ (fun z => good (alicePacket3 z.1)) := mul_comm _ _
    _ ≤ _ := hs

/-- `prob_answerableBob_global_ge_of_sharp_cutoff` with the edge hypothesis `2^(5-r)`. -/
theorem prob_answerableBob_global_ge_of_cutoff {V : Type*} [Fintype V] [LinearOrder V]
    {C : ℝ} (P : Condition39 C) {H : Hypergraph3 V} [NeZero P.t]
    [Nonempty (EdgeChoice H P.k)] (hq₀ : P.q₀ ≤ 2*P.ell₁)
    (F : AliceTable3 H P.k P.t) (G : BobTable3 V P.k P.t)
    (μ : FDist (DinSample H P.k P.t))
    (hμ : μ = dInPlus H P.k P.ell₁ P.ell₂ P.t P.s P.q₀ hq₀ P.ell₁_pos
      (betaNN P) (betaNN_le_one P))
    (htr : Transferable3 μ F G ((2:ℝ)^(-(P.q₀:ℝ))))
    (hq2 : 2 ≤ P.q₀) (r : ℕ) (hrq : r ≤ P.q₀)
    (hdensity : Real.exp (-(P.q₀ : ℝ)^3) ≤ (2 : ℝ)^(-513*(r : ℝ)^2)/2)
    (θ a : ℝ) (hθ : 0 ≤ θ)
    (hedge : (2 : ℝ)^(5-(r : ℝ)) ≤ θ^2-(2 : ℝ)^(-(P.ell₁ : ℝ)))
    (hwin : a+θ ≤ vrf3 μ F G) :
    a*Real.exp (-(29/20 : ℝ)*(P.ell₁:ℝ)^2) ≤ dinProb μ (fun z => ∃ c : Fin P.t,
      AnswerableBob P.ell₁ P.s P.q₀ c G (bobPacket3 z.2.2) z.2.1) := by
  exact prob_answerableBob_global_ge_of_sharp_cutoff P hq₀ F G μ hμ htr hq2 r hrq hdensity
    θ a hθ ((two_rpow_sharp_cutoff_budget hrq).trans hedge) hwin
/-- Equation (6.23) of TR26-179 for `q₀ ≥ 40`: if the verification probability is at least `δ/2`,
Bob's zoom-in is answerable at some critical index with probability at least
`exp(-(3/2)ℓ₁²)`. -/
theorem prob_answerableBob_global_ge {V : Type*} [Fintype V] [LinearOrder V]
    {C : ℝ} (P : Condition39 C) {H : Hypergraph3 V} [NeZero P.t]
    [Nonempty (EdgeChoice H P.k)] (hq₀ : P.q₀ ≤ 2*P.ell₁)
    (F : AliceTable3 H P.k P.t) (G : BobTable3 V P.k P.t)
    (μ : FDist (DinSample H P.k P.t))
    (hμ : μ = dInPlus H P.k P.ell₁ P.ell₂ P.t P.s P.q₀ hq₀ P.ell₁_pos
      (betaNN P) (betaNN_le_one P))
    (htr : Transferable3 μ F G ((2:ℝ)^(-(P.q₀:ℝ))))
    (hq40 : 40 ≤ P.q₀) (hwin : P.δ/2 ≤ vrf3 μ F G) :
    Real.exp (-(3/2 : ℝ)*(P.ell₁:ℝ)^2) ≤ dinProb μ (fun z => ∃ c : Fin P.t,
      AnswerableBob P.ell₁ P.s P.q₀ c G (bobPacket3 z.2.2) z.2.1) := by
  have hwin' : P.δ/4+(2 : ℝ)^(-(P.q₀ : ℝ)/40-2) ≤ vrf3 μ F G := by
    have hh := Params67.two_rpow_packet_le_delta_quarter P
    linarith
  have hg := prob_answerableBob_global_ge_of_cutoff P hq₀ F G μ hμ htr (by omega)
    (P.q₀/20+11) (DecodingCutoff.le_zoom hq40) (DecodingCutoff.threshold_le hq40)
    ((2 : ℝ)^(-(P.q₀ : ℝ)/40-2)) (P.δ/4) (by positivity)
    (DecodingCutoff.edge_budget hq40 (q₀_le_ell₁ P)) hwin'
  exact (Params67.exp_threeHalves_le_delta_quarter_mul_exp_twentyNineTwentieths P hq40).trans hg

namespace Params67
/-- `1 - (7/400)q₀ ≤ δ`, a linear lower bound on `δ` used for small `q₀`. -/
theorem delta_ge_linear {C : ℝ} (P : Condition39 C) :
    1 - (7/400 : ℝ)*(P.q₀ : ℝ) ≤ P.δ := by
  have hd := two_rpow_neg_q₀_div_forty_le_delta P
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ)<2)] at hd
  have he := Real.add_one_le_exp (Real.log 2 * (-(P.q₀ : ℝ)/40))
  have hl : Real.log 2 ≤ (7/10 : ℝ) := by linarith [Real.log_two_lt_d9]
  nlinarith [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg P.q₀)]
end Params67

/-- Equation (6.23) with the weighted degree-one expansion bound: if `a + θ` is at most the
verification probability, `θ ≥ 0`, and `θ² - 2^(-ℓ₁) ≥ weightedOneDecodingEdgeBound ℓ₁ q₀`, then
Bob's zoom-in is answerable with probability at least `a·exp(-(29/20)ℓ₁²)`. -/
theorem prob_answerableBob_global_ge_of_weighted_one {V : Type*} [Fintype V] [LinearOrder V]
    {C : ℝ} (P : Condition39 C) {H : Hypergraph3 V} [NeZero P.t]
    [Nonempty (EdgeChoice H P.k)] (hq₀ : P.q₀ ≤ 2*P.ell₁)
    (F : AliceTable3 H P.k P.t) (G : BobTable3 V P.k P.t)
    (μ : FDist (DinSample H P.k P.t))
    (hμ : μ = dInPlus H P.k P.ell₁ P.ell₂ P.t P.s P.q₀ hq₀ P.ell₁_pos
      (betaNN P) (betaNN_le_one P))
    (htr : Transferable3 μ F G ((2:ℝ)^(-(P.q₀:ℝ))))
    (hq2 : 2 ≤ P.q₀)
    (θ a : ℝ) (hθ : 0 ≤ θ)
    (hedge : weightedOneDecodingEdgeBound P.ell₁ P.q₀ ≤ θ^2-(2 : ℝ)^(-(P.ell₁ : ℝ)))
    (hwin : a+θ ≤ vrf3 μ F G) :
    a*Real.exp (-(29/20 : ℝ)*(P.ell₁:ℝ)^2) ≤ dinProb μ (fun z => ∃ c : Fin P.t,
      AnswerableBob P.ell₁ P.s P.q₀ c G (bobPacket3 z.2.2) z.2.1) := by
  classical
  have hell : 9 ≤ P.ell₁ := by
    have hqR : (2 : ℝ) ≤ P.q₀ := by exact_mod_cast hq2
    have hCq := C_mul_q₀_le_ell₁ P
    have h40q := mul_le_mul_of_nonneg_right P.hC (Nat.cast_nonneg P.q₀)
    have h : (9 : ℝ) ≤ P.ell₁ := by nlinarith only [hqR,hCq,h40q]
    exact_mod_cast h
  let good : AlicePacket3 H P.k P.t → Prop := fun pa =>
    θ ≤ vrf3AlicePacket μ F G pa
  let Ans := fun z : DinSample H P.k P.t => ∃ c : Fin P.t,
    AnswerableBob P.ell₁ P.s P.q₀ c G (bobPacket3 z.2.2) z.2.1
  let γ := Real.exp (-(29/20 : ℝ)*(P.ell₁:ℝ)^2)
  have htrue : dinProb μ (fun _ => True) = 1 := by
    rw [dinProb_eq_sum]
    simp only [ite_true, ← NNReal.coe_sum, μ.mass_one, NNReal.coe_one]
  have hcond (E : DinSample H P.k P.t → Prop) :
      dinCond μ (fun _ => True) E = dinProb μ E := by
    unfold dinCond
    simp only [true_and, htrue, div_one]
  have hm := sub_le_dinCond_fiber_threshold μ (fun _ => True) (Vrf3Event F G)
    (fun z => alicePacket3 z.1) (a := a+θ) (θ := θ) hθ
    (by rw [htrue]; norm_num) (by rw [hcond]; exact hwin)
  simp only [hcond,true_and,add_sub_cancel_right] at hm
  have hgood : a ≤ dinProb μ (fun z => good (alicePacket3 z.1)) := hm
  have hqell : P.q₀+1 ≤ P.ell₁ := by
    have hqpos : (1:ℝ) ≤ (P.q₀:ℝ) := by exact_mod_cast P.q₀_pos
    have hcq := C_mul_q₀_le_ell₁ P
    have h40q := mul_le_mul_of_nonneg_right P.hC (show 0 ≤ (P.q₀:ℝ) by positivity)
    have hr : (P.q₀:ℝ)+1 ≤ (P.ell₁:ℝ) := by nlinarith
    exact_mod_cast hr
  have hdim (pa : AlicePacket3 H P.k P.t) :
      P.q₀+P.ell₁ ≤ Module.finrank (ZMod 2) (alicePacketSpace pa) := by
    rw [finrank_alicePacketSpace]
    have hkℓ : P.ell₁ ≤ P.k := by exact_mod_cast cond39_ell₁_le_k P
    have hk : 1 ≤ P.k := P.k_pos
    have ht : 1 ≤ P.t := Nat.pos_of_ne_zero (NeZero.ne P.t)
    nlinarith [Nat.one_le_pow 2 P.k hk]
  have hdimNine (pa : AlicePacket3 H P.k P.t) :
      P.ell₁+9 ≤ Module.finrank (ZMod 2) (alicePacketSpace pa) := by
    rw [finrank_alicePacketSpace]
    have hkℓ : P.ell₁ ≤ P.k := by exact_mod_cast cond39_ell₁_le_k P
    have hk : 1 ≤ P.k := P.k_pos
    have ht : 1 ≤ P.t := Nat.pos_of_ne_zero (NeZero.ne P.t)
    have hkSq : P.k ≤ P.k^2 := le_self_pow₀ (n := 2) hk (by norm_num)
    have hkt : P.k^2 ≤ P.k^2*P.t := by nlinarith only [ht,Nat.zero_le (P.k^2)]
    nlinarith only [hkℓ,hkSq,hkt,hell]
  have hpoint (pa : AlicePacket3 H P.k P.t) :
      (if good pa then γ * dinProb μ (fun z => alicePacket3 z.1 = pa) else 0)
        ≤ dinProb μ (fun z => Ans z ∧ alicePacket3 z.1 = pa) := by
    by_cases hg : good pa
    · rw [ite_eq_left hg]
      by_cases hp : 0 < dinProb μ (fun z => alicePacket3 z.1 = pa)
      · have h := ProbAux.mul_prob_le_of_le_cond μ
          (prob_answerableBob_ge_of_weighted_one P hq₀ F G μ hμ htr pa hp hq2 hell (hdimNine pa) hqell (hdim pa) (by
            have hsquare := pow_le_pow_left₀ hθ hg 2
            exact hedge.trans ((sub_le_sub_right hsquare _).trans
              (prob_subEdgeAgrees_ge_vrf_sq_sub P hq₀ μ hμ pa F G))))
        exact h.trans_eq (dinProb_congr μ (fun z => and_comm))
      · have hz : dinProb μ (fun z => alicePacket3 z.1 = pa) = 0 :=
          le_antisymm (le_of_not_gt hp) (dinProb_nonneg _ _)
        rw [hz, mul_zero]
        exact dinProb_nonneg _ _
    · rw [ite_eq_right hg]
      exact dinProb_nonneg _ _
  have hs := Finset.sum_le_sum (fun pa (_ : pa ∈ Finset.univ) => hpoint pa)
  rw [← Finset.sum_filter, ← Finset.mul_sum, dinProb_fiberwise] at hs
  have hfold : (∑ pa ∈ Finset.univ.filter good, dinProb μ (fun z => alicePacket3 z.1 = pa))
      = dinProb μ (fun z => good (alicePacket3 z.1)) := by
    have h := dinProb_fiberwise_filter μ (fun _ => True) (fun z => alicePacket3 z.1) good
    simpa only [true_and] using h
  rw [hfold] at hs
  calc
    _ ≤ dinProb μ (fun z => good (alicePacket3 z.1))*γ :=
      mul_le_mul_of_nonneg_right hgood (Real.exp_pos _).le
    _ = γ*dinProb μ (fun z => good (alicePacket3 z.1)) := mul_comm _ _
    _ ≤ _ := hs

/-- Equation (6.23) at spectral cutoff `r`: if `a + θ` is at most the verification probability,
`θ ≥ 0`, and `θ² - 2^(-ℓ₁) ≥ spectralDecodingEdgeBound ℓ₁ q₀ r` (with the density and range
hypotheses of `prob_answerableBob_ge_of_spectral_cutoff`), then Bob's zoom-in is answerable with
probability at least `a·exp(-(29/20)ℓ₁²)`. -/
theorem prob_answerableBob_global_ge_of_spectral_cutoff {A : ℝ} {r : ℕ} (hA : spectralDensityBound r ≤ A) {V : Type*} [Fintype V] [LinearOrder V]
    {C : ℝ} (P : Condition39 C) {H : Hypergraph3 V} [NeZero P.t]
    [Nonempty (EdgeChoice H P.k)] (hq₀ : P.q₀ ≤ 2*P.ell₁)
    (F : AliceTable3 H P.k P.t) (G : BobTable3 V P.k P.t)
    (μ : FDist (DinSample H P.k P.t))
    (hμ : μ = dInPlus H P.k P.ell₁ P.ell₂ P.t P.s P.q₀ hq₀ P.ell₁_pos
      (betaNN P) (betaNN_le_one P))
    (htr : Transferable3 μ F G ((2:ℝ)^(-(P.q₀:ℝ))))
    (hq4 : 4 ≤ P.q₀) (hrpos : 0 < r) (hrq : r ≤ P.q₀)
    (hdensity : Real.exp (-(P.q₀ : ℝ)^3) ≤ (2 : ℝ)^(-A*(r : ℝ)^2)/2)
    (θ a : ℝ) (hθ : 0 ≤ θ)
    (hedge : spectralDecodingEdgeBound P.ell₁ P.q₀ r ≤ θ^2-(2 : ℝ)^(-(P.ell₁ : ℝ)))
    (hwin : a+θ ≤ vrf3 μ F G) :
    a*Real.exp (-(29/20 : ℝ)*(P.ell₁:ℝ)^2) ≤ dinProb μ (fun z => ∃ c : Fin P.t,
      AnswerableBob P.ell₁ P.s P.q₀ c G (bobPacket3 z.2.2) z.2.1) := by
  classical
  let good : AlicePacket3 H P.k P.t → Prop := fun pa =>
    θ ≤ vrf3AlicePacket μ F G pa
  let Ans := fun z : DinSample H P.k P.t => ∃ c : Fin P.t,
    AnswerableBob P.ell₁ P.s P.q₀ c G (bobPacket3 z.2.2) z.2.1
  let γ := Real.exp (-(29/20 : ℝ)*(P.ell₁:ℝ)^2)
  have htrue : dinProb μ (fun _ => True) = 1 := by
    rw [dinProb_eq_sum]
    simp only [ite_true, ← NNReal.coe_sum, μ.mass_one, NNReal.coe_one]
  have hcond (E : DinSample H P.k P.t → Prop) :
      dinCond μ (fun _ => True) E = dinProb μ E := by
    unfold dinCond
    simp only [true_and, htrue, div_one]
  have hm := sub_le_dinCond_fiber_threshold μ (fun _ => True) (Vrf3Event F G)
    (fun z => alicePacket3 z.1) (a := a+θ) (θ := θ) hθ
    (by rw [htrue]; norm_num) (by rw [hcond]; exact hwin)
  simp only [hcond,true_and,add_sub_cancel_right] at hm
  have hgood : a ≤ dinProb μ (fun z => good (alicePacket3 z.1)) := hm
  have hqell : P.q₀+1 ≤ P.ell₁ := by
    have hqpos : (1:ℝ) ≤ (P.q₀:ℝ) := by exact_mod_cast P.q₀_pos
    have hcq := C_mul_q₀_le_ell₁ P
    have h40q := mul_le_mul_of_nonneg_right P.hC (show 0 ≤ (P.q₀:ℝ) by positivity)
    have hr : (P.q₀:ℝ)+1 ≤ (P.ell₁:ℝ) := by nlinarith
    exact_mod_cast hr
  have hdim (pa : AlicePacket3 H P.k P.t) :
      P.q₀+P.ell₁ ≤ Module.finrank (ZMod 2) (alicePacketSpace pa) := by
    rw [finrank_alicePacketSpace]
    have hkℓ : P.ell₁ ≤ P.k := by exact_mod_cast cond39_ell₁_le_k P
    have hk : 1 ≤ P.k := P.k_pos
    have ht : 1 ≤ P.t := Nat.pos_of_ne_zero (NeZero.ne P.t)
    nlinarith [Nat.one_le_pow 2 P.k hk]
  have hpoint (pa : AlicePacket3 H P.k P.t) :
      (if good pa then γ * dinProb μ (fun z => alicePacket3 z.1 = pa) else 0)
        ≤ dinProb μ (fun z => Ans z ∧ alicePacket3 z.1 = pa) := by
    by_cases hg : good pa
    · rw [ite_eq_left hg]
      by_cases hp : 0 < dinProb μ (fun z => alicePacket3 z.1 = pa)
      · have h := ProbAux.mul_prob_le_of_le_cond μ
          (prob_answerableBob_ge_of_spectral_cutoff (r := r) hA P hq₀ F G μ hμ htr pa hp hq4 hrpos hrq hdensity hqell (hdim pa) (by
            have hsquare := pow_le_pow_left₀ hθ hg 2
            exact hedge.trans ((sub_le_sub_right hsquare _).trans
              (prob_subEdgeAgrees_ge_vrf_sq_sub P hq₀ μ hμ pa F G))))
        exact h.trans_eq (dinProb_congr μ (fun z => and_comm))
      · have hz : dinProb μ (fun z => alicePacket3 z.1 = pa) = 0 :=
          le_antisymm (le_of_not_gt hp) (dinProb_nonneg _ _)
        rw [hz, mul_zero]
        exact dinProb_nonneg _ _
    · rw [ite_eq_right hg]
      exact dinProb_nonneg _ _
  have hs := Finset.sum_le_sum (fun pa (_ : pa ∈ Finset.univ) => hpoint pa)
  rw [← Finset.sum_filter, ← Finset.mul_sum, dinProb_fiberwise] at hs
  have hfold : (∑ pa ∈ Finset.univ.filter good, dinProb μ (fun z => alicePacket3 z.1 = pa))
      = dinProb μ (fun z => good (alicePacket3 z.1)) := by
    have h := dinProb_fiberwise_filter μ (fun _ => True) (fun z => alicePacket3 z.1) good
    simpa only [true_and] using h
  rw [hfold] at hs
  calc
    _ ≤ dinProb μ (fun z => good (alicePacket3 z.1))*γ :=
      mul_le_mul_of_nonneg_right hgood (Real.exp_pos _).le
    _ = γ*dinProb μ (fun z => good (alicePacket3 z.1)) := mul_comm _ _
    _ ≤ _ := hs

/-- Equation (6.23) for `5 ≤ q₀ < 8`: if the verification probability is at least
`δ - 2·2^(-q₀)`, Bob's zoom-in is answerable with probability at least `exp(-(3/2)ℓ₁²)`. -/
theorem prob_answerableBob_global_ge_of_five_le_q₀ {V : Type*} [Fintype V] [LinearOrder V]
    {C : ℝ} (P : Condition39 C) {H : Hypergraph3 V} [NeZero P.t]
    [Nonempty (EdgeChoice H P.k)]
    (F : AliceTable3 H P.k P.t) (G : BobTable3 V P.k P.t)
    (μ : FDist (DinSample H P.k P.t))
    (hμ : μ=dInPlus H P.k P.ell₁ P.ell₂ P.t P.s P.q₀ P.q₀_le P.ell₁_pos (betaNN P) (betaNN_le_one P))
    (htr : Transferable3 μ F G ((2 : ℝ)^(-(P.q₀ : ℝ))))
    (hq5 : 5 ≤ P.q₀) (hq8 : P.q₀ < 8)
    (hwin : P.δ-2*(2 : ℝ)^(-(P.q₀ : ℝ)) ≤ vrf3 μ F G) :
    Real.exp (-(3/2 : ℝ)*(P.ell₁ : ℝ)^2) ≤ dinProb μ (fun z => ∃ c : Fin P.t,
      AnswerableBob P.ell₁ P.s P.q₀ c G (bobPacket3 z.2.2) z.2.1) := by
  have hell : 8 ≤ P.ell₁ := by
    have hqR : (5 : ℝ) ≤ P.q₀ := by exact_mod_cast hq5
    have hh := C_mul_q₀_le_ell₁ P
    have hl : (8 : ℝ) ≤ P.ell₁ := by nlinarith [P.hC]
    exact_mod_cast hl
  have hd := Params67.delta_ge_linear P
  have hpacket : (1/512 : ℝ)+(5/6 : ℝ) ≤ vrf3 μ F G := by
    by_cases hq6 : 6 ≤ P.q₀
    · have hqR : (P.q₀ : ℝ) ≤ 7 := by exact_mod_cast (show P.q₀ ≤ 7 by omega)
      have hh : (2 : ℝ)^(-(P.q₀ : ℝ)) ≤ (2 : ℝ)^(-(6 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
          have hqr : (6 : ℝ) ≤ P.q₀ := by exact_mod_cast hq6
          linarith)
      have hp : 2*(2 : ℝ)^(-(P.q₀ : ℝ)) ≤ (1/32 : ℝ) := by
        norm_num [Real.rpow_neg (by norm_num : (0 : ℝ)≤2)] at hh ⊢
        linarith
      linarith
    · have hqR : (P.q₀ : ℝ) ≤ 5 := by exact_mod_cast (show P.q₀ ≤ 5 by omega)
      have hh : (2 : ℝ)^(-(P.q₀ : ℝ)) ≤ (2 : ℝ)^(-(5 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
          have hqr : (5 : ℝ) ≤ P.q₀ := by exact_mod_cast hq5
          linarith)
      have hp : 2*(2 : ℝ)^(-(P.q₀ : ℝ)) ≤ (1/16 : ℝ) := by
        norm_num [Real.rpow_neg (by norm_num : (0 : ℝ)≤2)] at hh ⊢
        linarith
      linarith
  have hg := prob_answerableBob_global_ge_of_spectral_cutoff (r := 1)
    (spectralDensityBound_le 1) P P.q₀_le F G μ hμ htr
    (by omega) (by norm_num) (by omega)
    (by simpa only [Nat.cast_one] using DecodingCutoff.fixed_one_density_153 hq5)
    (5/6) (1/512) (by norm_num)
    ((spectralDecodingEdgeBound_le_coarse (q₀_le_ell₁ P)).trans
      (DecodingCutoff.fixed_one_small_edge_budget hq5 hell)) hpacket
  exact (Params67.exp_threeHalves_le_fixed_packet_mass P).trans hg

/-- Equation (6.23) for `8 ≤ q₀ < 21`: if the verification probability is at least
`δ - 2·2^(-q₀)`, Bob's zoom-in is answerable with probability at least `exp(-(3/2)ℓ₁²)`. -/
theorem prob_answerableBob_global_ge_of_eight_le_q₀ {V : Type*} [Fintype V] [LinearOrder V]
    {C : ℝ} (P : Condition39 C) {H : Hypergraph3 V} [NeZero P.t]
    [Nonempty (EdgeChoice H P.k)]
    (F : AliceTable3 H P.k P.t) (G : BobTable3 V P.k P.t)
    (μ : FDist (DinSample H P.k P.t))
    (hμ : μ=dInPlus H P.k P.ell₁ P.ell₂ P.t P.s P.q₀ P.q₀_le P.ell₁_pos (betaNN P) (betaNN_le_one P))
    (htr : Transferable3 μ F G ((2 : ℝ)^(-(P.q₀ : ℝ))))
    (hq8 : 8 ≤ P.q₀) (hq21 : P.q₀ < 21)
    (hwin : P.δ-2*(2 : ℝ)^(-(P.q₀ : ℝ)) ≤ vrf3 μ F G) :
    Real.exp (-(3/2 : ℝ)*(P.ell₁ : ℝ)^2) ≤ dinProb μ (fun z => ∃ c : Fin P.t,
      AnswerableBob P.ell₁ P.s P.q₀ c G (bobPacket3 z.2.2) z.2.1) := by
  have hell : 16 ≤ P.ell₁ := by
    have hqR : (8 : ℝ) ≤ P.q₀ := by exact_mod_cast hq8
    have hh := C_mul_q₀_le_ell₁ P
    have hl : (16 : ℝ) ≤ P.ell₁ := by nlinarith [P.hC]
    exact_mod_cast hl
  have hd := Params67.delta_ge_linear P
  have hp : 2*(2 : ℝ)^(-(P.q₀ : ℝ)) ≤ (1/128 : ℝ) := by
    have hh : (2 : ℝ)^(-(P.q₀ : ℝ)) ≤ (2 : ℝ)^(-(8 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        have hqr : (8 : ℝ) ≤ P.q₀ := by exact_mod_cast hq8
        linarith)
    norm_num [Real.rpow_neg (by norm_num : (0 : ℝ)≤2)] at hh ⊢
    linarith
  by_cases hq12 : 12 ≤ P.q₀
  · have hqR : (P.q₀ : ℝ) ≤ 20 := by exact_mod_cast (show P.q₀ ≤ 20 by omega)
    have hpacket : (1/512 : ℝ)+(3/5 : ℝ) ≤ vrf3 μ F G := by linarith
    have hg := prob_answerableBob_global_ge_of_spectral_cutoff (r := 2)
      ((spectralDensityBound_le 2).trans (by norm_num : (153 : ℝ) ≤ 513)) P P.q₀_le F G μ hμ htr
      (by omega) (by norm_num) (by omega) (DecodingCutoff.fixed_two_threshold_le hq12)
      (3/5) (1/512) (by norm_num)
      ((spectralDecodingEdgeBound_le_coarse (q₀_le_ell₁ P)).trans
        (DecodingCutoff.fixed_two_edge_budget hq12 hell)) hpacket
    exact (Params67.exp_threeHalves_le_fixed_packet_mass P).trans hg
  · have hqR : (P.q₀ : ℝ) ≤ 11 := by exact_mod_cast (show P.q₀ ≤ 11 by omega)
    have hpacket : (1/512 : ℝ)+(79/100 : ℝ) ≤ vrf3 μ F G := by linarith
    have hg := prob_answerableBob_global_ge_of_spectral_cutoff (r := 1)
      ((spectralDensityBound_le 1).trans (by norm_num : (153 : ℝ) ≤ 513)) P P.q₀_le F G μ hμ htr
      (by omega) (by norm_num) (by omega) (by simpa only [Nat.cast_one] using DecodingCutoff.fixed_one_threshold_le hq8)
      (79/100) (1/512) (by norm_num)
      ((spectralDecodingEdgeBound_le_coarse (q₀_le_ell₁ P)).trans
        (DecodingCutoff.fixed_one_edge_budget hq8 hell)) hpacket
    exact (Params67.exp_threeHalves_le_fixed_packet_mass P).trans hg

/-- Equation (6.23) for `21 ≤ q₀ < 40`: if the verification probability is at least
`δ - 2·2^(-q₀)`, Bob's zoom-in is answerable with probability at least `exp(-(3/2)ℓ₁²)`. -/
theorem prob_answerableBob_global_ge_of_twentyOne_le_q₀ {V : Type*} [Fintype V] [LinearOrder V]
    {C : ℝ} (P : Condition39 C) {H : Hypergraph3 V} [NeZero P.t]
    [Nonempty (EdgeChoice H P.k)]
    (F : AliceTable3 H P.k P.t) (G : BobTable3 V P.k P.t)
    (μ : FDist (DinSample H P.k P.t))
    (hμ : μ=dInPlus H P.k P.ell₁ P.ell₂ P.t P.s P.q₀ P.q₀_le P.ell₁_pos (betaNN P) (betaNN_le_one P))
    (htr : Transferable3 μ F G ((2 : ℝ)^(-(P.q₀ : ℝ))))
    (hq21 : 21 ≤ P.q₀) (hq40 : P.q₀ < 40)
    (hwin : P.δ-2*(2 : ℝ)^(-(P.q₀ : ℝ)) ≤ vrf3 μ F G) :
    Real.exp (-(3/2 : ℝ)*(P.ell₁ : ℝ)^2) ≤ dinProb μ (fun z => ∃ c : Fin P.t,
      AnswerableBob P.ell₁ P.s P.q₀ c G (bobPacket3 z.2.2) z.2.1) := by
  have hell : 16 ≤ P.ell₁ := by have hh := q₀_le_ell₁ P; omega
  have hpacket : (1/512 : ℝ)+(129/256 : ℝ) ≤ vrf3 μ F G := by
    have hd := Params67.delta_ge_of_q₀_lt_forty P hq40
    have hh : (2 : ℝ)^(-(P.q₀ : ℝ)) ≤ (2 : ℝ)^(-(11 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        have hqr : (21 : ℝ) ≤ P.q₀ := by exact_mod_cast hq21
        linarith)
    have hp : 2*(2 : ℝ)^(-(P.q₀ : ℝ)) ≤ (1/1024 : ℝ) := by
      norm_num [Real.rpow_neg (by norm_num : (0 : ℝ)≤2)] at hh ⊢
      linarith
    linarith
  have hg := prob_answerableBob_global_ge_of_sharp_cutoff P P.q₀_le F G μ hμ htr
    (by omega) 5 (by omega) (DecodingCutoff.fixed_five_threshold_le hq21)
    (129/256) (1/512) (by norm_num) (DecodingCutoff.fixed_five_edge_budget hq21 hell) hpacket
  exact (Params67.exp_threeHalves_le_fixed_packet_mass P).trans hg

/-- Equation (6.23) for `26 ≤ q₀ < 40`, a special case of
`prob_answerableBob_global_ge_of_twentyOne_le_q₀`. -/
theorem prob_answerableBob_global_ge_of_small_parameters {V : Type*} [Fintype V] [LinearOrder V]
    {C : ℝ} (P : Condition39 C) {H : Hypergraph3 V} [NeZero P.t]
    [Nonempty (EdgeChoice H P.k)]
    (F : AliceTable3 H P.k P.t) (G : BobTable3 V P.k P.t)
    (μ : FDist (DinSample H P.k P.t))
    (hμ : μ=dInPlus H P.k P.ell₁ P.ell₂ P.t P.s P.q₀ P.q₀_le P.ell₁_pos (betaNN P) (betaNN_le_one P))
    (htr : Transferable3 μ F G ((2 : ℝ)^(-(P.q₀ : ℝ))))
    (hq26 : 26 ≤ P.q₀) (hq40 : P.q₀ < 40)
    (hwin : P.δ-2*(2 : ℝ)^(-(P.q₀ : ℝ)) ≤ vrf3 μ F G) :
    Real.exp (-(3/2 : ℝ)*(P.ell₁ : ℝ)^2) ≤ dinProb μ (fun z => ∃ c : Fin P.t,
      AnswerableBob P.ell₁ P.s P.q₀ c G (bobPacket3 z.2.2) z.2.1) := by
  exact prob_answerableBob_global_ge_of_twentyOne_le_q₀ P F G μ hμ htr (by omega) hq40 hwin


end Hardness.FourToOne.Inner
