import Hardness.FourToOne.Inner.Soundness

set_option synthInstance.maxSize 4000

/-!
# Claim 6.58: the two uniform extensions

The second and third events in the proof of Claim 6.58 of TR26-179 ("On the Hardness of 4-to-1
Games with Perfect Completeness"). Suppose Alice holds a pair `(f_A, W_A)` of her list that
dominates Bob's partial answer `(f_B, W_B)`. Alice extends `f_A` uniformly to a functional on her
packet space `𝒱(ℰ)` and Bob independently extends `f_B` uniformly to `𝒱(ℰ')`. With probability at
least `2^{-3q₀}` Alice's extension is SNR-satisfying and Bob's is its restriction, which is
exactly acceptance by the Game2c verifier (`prob_pruned_extension_answers_accept_ge`).

The choice of Alice's pair is in `Hardness.FourToOne.Inner.Strategy.Selection`, and the full
randomized strategy in `Hardness.FourToOne.Inner.Strategy.PrivateAnswers`.
-/

namespace Hardness.FourToOne.Inner

open scoped BigOperators Classical
open Probability Games FourToOne.Outer FourToOne.Middle
open Grassmann Boolean UniqueGames.DKKMS
noncomputable section

variable {A : Type*} [AddCommGroup A] [Module (ZMod 2) A] [Fintype A]
  [Fintype (A →ₗ[ZMod 2] ZMod 2)]

/-- The uniform distribution on the linear functionals `g : A → F₂` that extend `f : W → F₂`. -/
def uniformExtension (W : Submodule (ZMod 2) A) (f : W →ₗ[ZMod 2] ZMod 2) :
    FDist (A →ₗ[ZMod 2] ZMod 2) := by
  classical
  have : Nonempty {g : A →ₗ[ZMod 2] ZMod 2 // ∀ x : W, g (x : A) = f x} := by
    obtain ⟨g, hg⟩ := LinearMap.exists_extend f
    exact ⟨⟨g, fun x => LinearMap.congr_fun hg x⟩⟩
  exact (FDist.uniform {g : A →ₗ[ZMod 2] ZMod 2 // ∀ x : W, g (x : A) = f x}).map Subtype.val

/-- The probability of an event `E` under `uniformExtension W f` is the fraction of extensions of
`f` that satisfy `E`. -/
theorem uniformExtension_prob (W : Submodule (ZMod 2) A) (f : W →ₗ[ZMod 2] ZMod 2)
    (E : (A →ₗ[ZMod 2] ZMod 2) → Prop) :
    dinProb (uniformExtension W f) E =
      (Nat.card {g : A →ₗ[ZMod 2] ZMod 2 // (∀ x : W, g (x : A) = f x) ∧ E g} : ℝ) /
      (Nat.card {g : A →ₗ[ZMod 2] ZMod 2 // ∀ x : W, g (x : A) = f x} : ℝ) := by
  classical
  have : Nonempty {g : A →ₗ[ZMod 2] ZMod 2 // ∀ x : W, g (x : A) = f x} := by
    obtain ⟨g, hg⟩ := LinearMap.exists_extend f
    exact ⟨⟨g, fun x => LinearMap.congr_fun hg x⟩⟩
  unfold uniformExtension
  rw [dinProb_map]
  change (FDist.uniform {g : A →ₗ[ZMod 2] ZMod 2 // ∀ x : W, g (x : A) = f x}).prob
    (fun g => E g.1) = _
  rw [FDist.uniform_prob_eq_average_indicator]
  have hnum : (∑ g : {g : A →ₗ[ZMod 2] ZMod 2 // ∀ x : W, g (x : A) = f x},
        if E g.1 then (1 : ℝ) else 0) =
      (Nat.card {g : A →ₗ[ZMod 2] ZMod 2 // (∀ x : W, g (x : A) = f x) ∧ E g} : ℝ) := by
    rw [← Nat.card_congr
      (Equiv.subtypeSubtypeEquivSubtypeInter
        (fun g : A →ₗ[ZMod 2] ZMod 2 => ∀ x : W, g (x : A) = f x) E)]
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole]
  rw [hnum]
  simp only [Nat.card_eq_fintype_card]

/-- Every functional in the support of `uniformExtension W f` extends `f`. -/
theorem uniformExtension_support (W : Submodule (ZMod 2) A)
    (f : W →ₗ[ZMod 2] ZMod 2) (g : A →ₗ[ZMod 2] ZMod 2)
    (hg : (uniformExtension W f).p g ≠ 0) :
    ∀ x : W, g (x : A) = f x := by
  classical
  unfold uniformExtension at hg
  obtain ⟨g', _, hval⟩ := exists_of_map_p_ne_zero hg
  rw [← hval]
  exact g'.property

/-- A fixed extension of `f` is sampled with probability `2^{-(dim A - dim W)}`. -/
theorem uniformExtension_hit [Module.Finite (ZMod 2) A]
    (W : Submodule (ZMod 2) A) (f : W →ₗ[ZMod 2] ZMod 2)
    (target : A →ₗ[ZMod 2] ZMod 2) (ht : ∀ x : W, target (x : A) = f x) :
    dinProb (uniformExtension W f) (fun g => g = target) =
      ((2 : ℝ) ^ (Module.finrank (ZMod 2) A - Module.finrank (ZMod 2) W))⁻¹ := by
  classical
  rw [uniformExtension_prob]
  let e : {g : A →ₗ[ZMod 2] ZMod 2 // (∀ x : W, g (x : A) = f x) ∧ g = target} ≃ Unit :=
    { toFun := fun _ => Unit.unit
      invFun := fun _ => ⟨target, ht, rfl⟩
      left_inv := fun g => Subtype.ext g.property.2.symm
      right_inv := fun _ => rfl }
  have hnum : Nat.card {g : A →ₗ[ZMod 2] ZMod 2 //
      (∀ x : W, g (x : A) = f x) ∧ g = target} = 1 := by
    rw [Nat.card_congr e]
    simp
  have htypes : {g : A →ₗ[ZMod 2] ZMod 2 // ∀ x : W, g (x : A) = f x} =
      {g : A →ₗ[ZMod 2] ZMod 2 // ∀ v ∈ W, g v = target v} := by
    congr 1
    funext g
    apply propext
    constructor
    · intro h v hv
      exact (h ⟨v, hv⟩).trans (ht ⟨v, hv⟩).symm
    · intro h x
      exact (h x x.property).trans (ht x)
  rw [hnum, htypes, natCard_extensions W target]
  simp only [Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, one_div]

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- The second and third events of Claim 6.58. Let `F` be an Alice-table whose non-nil entries
are restrictions of the strategy's SNR-satisfying Alice answers, and let `p = (f_A, W_A)` be in
`LIST_{Q'}^τ` of Alice's row on her packet space `𝒱(ℰ)`, for a zoom-in `Q'` of dimension at most
`q₀`. Let `(f_B, W_B)` be a partial answer on Bob's packet space `𝒱(ℰ') ≤ 𝒱(ℰ)` with
`codim W_B ≤ q₀`, `W_B ⊆ W_A` and `f_A = f_B` on `W_B`. Then, extending `f_A` and `f_B`
independently and uniformly, with probability at least `2^{-3q₀}` Alice's extension is
SNR-satisfying on `𝒩(ℰ,𝒰)` and Bob's extension is the restriction of Alice's. The two factors are
`2^{-2q₀}` for Alice (`prob_pruned_intrinsic_extension_snr_ge`) and `2^{-q₀}` for Bob
(`uniformExtension_hit`). -/
theorem prob_pruned_extensions_succeed_ge {C : ℝ} (P : Condition39 C)
    {H : Hypergraph3 V} [NeZero P.t] [Nonempty (EdgeChoice H P.k)]
    (σ : Strategy (BobQ3 V P.k P.t) (AliceQ3 H P.k P.t)
      (PacketVec V P.k P.t) (PacketVec V P.k P.t))
    (F : AliceTable3 H P.k P.t) (pa : AlicePacket3 H P.k P.t)
    (hrows : ∀ y, F y ≠ none →
      SNRSatisfying (packetOf y.1 y.2.1)
        ((funOfCoeff (σ.2 (foldAlice y))).domRestrict (packetOf y.1 y.2.1).packetN) ∧
      F y = some ((funOfCoeff (σ.2 (foldAlice y))).domRestrict y.2.2))
    (Q' : Submodule (ZMod 2) (PacketVec V P.k P.t))
    (hQA : Q' ≤ alicePacketSpace pa) (hQ : Module.finrank (ZMod 2) Q' ≤ P.q₀)
    (p : Pair (alicePacketSpace pa))
    (hp : p ∈ LIST P.ell₁ (2 * P.q₀) P.τ
      (Submodule.comap (alicePacketSpace pa).subtype Q') (aliceIntrinsicRow P.ell₁ F pa))
    (pb : BobPacket3 V P.k P.t) (hBA : bobPacketSpace pb ≤ alicePacketSpace pa)
    (fB : PacketVec V P.k P.t →ₗ[ZMod 2] ZMod 2)
    (WB : Submodule (ZMod 2) (PacketVec V P.k P.t)) (hWB : WB ≤ bobPacketSpace pb)
    (hcodim : relCodim (bobPacketSpace pb) WB ≤ P.q₀)
    (hWdom : WB ≤ liftSub (alicePacketSpace pa) p.W)
    (hval : ∀ x : p.W, ((x : alicePacketSpace pa) : PacketVec V P.k P.t) ∈ WB →
      p.g x = fB ((x : alicePacketSpace pa) : PacketVec V P.k P.t)) :
    let A := alicePacketSpace pa
    let B := bobPacketSpace pb
    let BW := Submodule.comap B.subtype WB
    let bf := (fB.comp B.subtype).domRestrict BW
    let inclN : (packetOf pa.1 pa.2).packetN →ₗ[ZMod 2] A :=
      Submodule.inclusion (packetOf pa.1 pa.2).packetN_le_packetSpace
    ((2 : ℝ)^(3 * P.q₀))⁻¹ ≤
      dinProb ((uniformExtension p.W p.g).prod (uniformExtension BW bf))
        (fun z => SNRSatisfying (packetOf pa.1 pa.2) (z.1.comp inclN) ∧
          z.2 = z.1.comp (Submodule.inclusion hBA)) := by
  classical
  dsimp only
  let A := alicePacketSpace pa
  let B := bobPacketSpace pb
  let BW := Submodule.comap B.subtype WB
  let bf := (fB.comp B.subtype).domRestrict BW
  let inclN : (packetOf pa.1 pa.2).packetN →ₗ[ZMod 2] A :=
    Submodule.inclusion (packetOf pa.1 pa.2).packetN_le_packetSpace
  let Legal (a : A →ₗ[ZMod 2] ZMod 2) := SNRSatisfying (packetOf pa.1 pa.2) (a.comp inclN)
  let μA := uniformExtension p.W p.g
  let μB := uniformExtension BW bf
  have hAlice : ((2 : ℝ)^(2 * P.q₀))⁻¹ ≤ dinProb μA Legal := by
    rw [uniformExtension_prob]
    exact prob_pruned_intrinsic_extension_snr_ge P σ F pa hrows Q' hQA hQ p hp
  have hBWdim : Module.finrank (ZMod 2) B-Module.finrank (ZMod 2) BW ≤ P.q₀ := by
    rw [(Submodule.comapSubtypeEquivOfLe hWB).finrank_eq]
    exact hcodim
  have hBob (a : A →ₗ[ZMod 2] ZMod 2) (ha : μA.p a ≠ 0) :
      ((2 : ℝ)^P.q₀)⁻¹ ≤ dinProb μB (fun b => b = a.comp (Submodule.inclusion hBA)) := by
    have hExt := uniformExtension_support p.W p.g a ha
    have ht (x : BW) : (a.comp (Submodule.inclusion hBA)) (x : B) = bf x := by
      have hm : Submodule.inclusion hBA (x : B) ∈ Submodule.comap A.subtype (liftSub A p.W) :=
        hWdom x.property
      change Submodule.inclusion hBA (x : B) ∈ Submodule.comap A.subtype
        (Submodule.map A.subtype p.W) at hm
      rw [Submodule.comap_map_eq_of_injective A.injective_subtype] at hm
      exact (hExt ⟨Submodule.inclusion hBA (x : B), hm⟩).trans
        (hval ⟨Submodule.inclusion hBA (x : B), hm⟩ x.property)
    rw [uniformExtension_hit BW bf _ ht]
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity : 0 < (2 : ℝ)^
      (Module.finrank (ZMod 2) B-Module.finrank (ZMod 2) BW))
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hBWdim)
  have hpoint (a : A →ₗ[ZMod 2] ZMod 2) :
      (μA.p a : ℝ)*(if Legal a then ((2 : ℝ)^P.q₀)⁻¹ else 0) ≤
        (μA.p a : ℝ)*dinProb μB (fun b => Legal a ∧ b = a.comp (Submodule.inclusion hBA)) := by
    by_cases ha : μA.p a = 0
    · simp only [ha, NNReal.coe_zero, zero_mul,le_refl]
    by_cases hlegal : Legal a
    · rw [ite_eq_left hlegal, dinProb_congr μB (F := fun b => b = a.comp (Submodule.inclusion hBA))
        (fun b => by simp only [hlegal, true_and])]
      exact mul_le_mul_of_nonneg_left (hBob a ha) (NNReal.coe_nonneg _)
    · rw [ite_eq_right hlegal,mul_zero]
      exact mul_nonneg (NNReal.coe_nonneg _) (dinProb_nonneg _ _)
  have hsum := Finset.sum_le_sum (fun a (_ : a ∈ Finset.univ) => hpoint a)
  have hleft : (∑ a, (μA.p a : ℝ)*(if Legal a then ((2 : ℝ)^P.q₀)⁻¹ else 0)) =
      ((2 : ℝ)^P.q₀)⁻¹*dinProb μA Legal := by
    rw [dinProb_eq_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
  have hright : dinProb (μA.prod μB)
      (fun z => Legal z.1 ∧ z.2 = z.1.comp (Submodule.inclusion hBA)) =
      ∑ a, (μA.p a : ℝ)*dinProb μB (fun b => Legal a ∧ b = a.comp (Submodule.inclusion hBA)) := by
    rw [FDist.prod, dinProb_bind]
    simp_rw [dinProb_map]
  rw [hleft, ← hright] at hsum
  calc ((2 : ℝ)^(3 * P.q₀))⁻¹ =
        ((2 : ℝ)^P.q₀)⁻¹*((2 : ℝ)^(2 * P.q₀))⁻¹ := by
          rw [← mul_inv, ← pow_add]
          congr 2
          omega
       _ ≤ ((2 : ℝ)^P.q₀)⁻¹*dinProb μA Legal :=
         mul_le_mul_of_nonneg_left hAlice (by positivity)
       _ ≤ _ := hsum

/-- The Game2c verifier accepts the coefficient encodings of functionals `a` on `𝒱(ℰ)` and `b` on
`𝒱(ℰ')` exactly when `a` is SNR-satisfying on `𝒩(ℰ,𝒰)` and `b` is the restriction of `a`. -/
theorem game2c_accept_intrinsic_extensions {V : Type*} [Fintype V] [LinearOrder V]
    {H : Hypergraph3 V} (k ell₂ t s₁ q₀ : ℕ) (β : NNReal) (hβ : β ≤ 1)
    [NeZero t] [Nonempty (EdgeChoice H k)]
    (pa : AlicePacket3 H k t) (pb : BobPacket3 V k t)
    (hBA : bobPacketSpace pb ≤ alicePacketSpace pa)
    (c : Fin t) (adv : MixedAdvice (VertexIndex V k) t q₀ (advLength q₀ s₁))
    (a : alicePacketSpace pa →ₗ[ZMod 2] ZMod 2)
    (b : bobPacketSpace pb →ₗ[ZMod 2] ZMod 2) :
    (game2c H k ell₂ t s₁ q₀ β hβ).accept
      (pb.1,(c,adv),pb.2) (pa.1,(c,adv),pa.2)
      (coeffVec (extendFun b)) (coeffVec (extendFun a)) ↔
    SNRSatisfying (packetOf pa.1 pa.2)
      (a.comp (Submodule.inclusion (packetOf pa.1 pa.2).packetN_le_packetSpace)) ∧
      b = a.comp (Submodule.inclusion hBA) := by
  rw [game2c_accept, funOfCoeff_coeffVec, funOfCoeff_coeffVec]
  have hn : (extendFun a).domRestrict (packetOf pa.1 pa.2).packetN =
      a.comp (Submodule.inclusion (packetOf pa.1 pa.2).packetN_le_packetSpace) := by
    ext x
    exact extendFun_apply a ⟨x,(packetOf pa.1 pa.2).packetN_le_packetSpace x.property⟩
  rw [hn]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h
    ext x
    have hh := h x x.property
    rw [extendFun_apply b x,extendFun_apply a ⟨x, hBA x.property⟩] at hh
    exact hh
  · intro h x hx
    have hh := LinearMap.congr_fun h ⟨x, hx⟩
    exact (extendFun_apply b ⟨x, hx⟩).trans (hh.trans (extendFun_apply a ⟨x, hBA hx⟩).symm)

/-- `prob_pruned_extensions_succeed_ge` for the Game2c verifier: under the same hypotheses, the
coefficient encodings of the two independent uniform extensions are accepted with probability at
least `2^{-3q₀}`. -/
theorem prob_pruned_extension_answers_accept_ge {C : ℝ} (P : Condition39 C)
    {H : Hypergraph3 V} [NeZero P.t] [Nonempty (EdgeChoice H P.k)]
    (σ : Strategy (BobQ3 V P.k P.t) (AliceQ3 H P.k P.t)
      (PacketVec V P.k P.t) (PacketVec V P.k P.t))
    (F : AliceTable3 H P.k P.t) (pa : AlicePacket3 H P.k P.t)
    (hrows : ∀ y, F y ≠ none →
      SNRSatisfying (packetOf y.1 y.2.1)
        ((funOfCoeff (σ.2 (foldAlice y))).domRestrict (packetOf y.1 y.2.1).packetN) ∧
      F y = some ((funOfCoeff (σ.2 (foldAlice y))).domRestrict y.2.2))
    (Q' : Submodule (ZMod 2) (PacketVec V P.k P.t))
    (hQA : Q' ≤ alicePacketSpace pa) (hQ : Module.finrank (ZMod 2) Q' ≤ P.q₀)
    (p : Pair (alicePacketSpace pa))
    (hp : p ∈ LIST P.ell₁ (2 * P.q₀) P.τ
      (Submodule.comap (alicePacketSpace pa).subtype Q') (aliceIntrinsicRow P.ell₁ F pa))
    (pb : BobPacket3 V P.k P.t) (hBA : bobPacketSpace pb ≤ alicePacketSpace pa)
    (fB : PacketVec V P.k P.t →ₗ[ZMod 2] ZMod 2)
    (WB : Submodule (ZMod 2) (PacketVec V P.k P.t)) (hWB : WB ≤ bobPacketSpace pb)
    (hcodim : relCodim (bobPacketSpace pb) WB ≤ P.q₀)
    (hWdom : WB ≤ liftSub (alicePacketSpace pa) p.W)
    (hval : ∀ x : p.W, ((x : alicePacketSpace pa) : PacketVec V P.k P.t) ∈ WB →
      p.g x = fB ((x : alicePacketSpace pa) : PacketVec V P.k P.t))
    (s₁ : ℕ) (c : Fin P.t)
    (adv : MixedAdvice (VertexIndex V P.k) P.t P.q₀ (advLength P.q₀ s₁)) :
    let B := bobPacketSpace pb
    let BW := Submodule.comap B.subtype WB
    let bf := (fB.comp B.subtype).domRestrict BW
    ((2 : ℝ)^(3 * P.q₀))⁻¹ ≤
      dinProb (((uniformExtension p.W p.g).prod (uniformExtension BW bf)).map
        (fun z => (coeffVec (extendFun z.2), coeffVec (extendFun z.1))))
        (fun z => (game2c H P.k P.ell₂ P.t s₁ P.q₀ (betaNN P) (betaNN_le_one P)).accept
          (pb.1,(c,adv),pb.2) (pa.1,(c,adv),pa.2) z.1 z.2) := by
  classical
  dsimp only
  rw [dinProb_map]
  have h := prob_pruned_extensions_succeed_ge P σ F pa hrows Q' hQA hQ p hp pb hBA
    fB WB hWB hcodim hWdom hval
  refine h.trans_eq ?_
  apply dinProb_congr
  intro z
  exact (game2c_accept_intrinsic_extensions
    P.k P.ell₂ P.t s₁ P.q₀ (betaNN P) (betaNN_le_one P) pa pb hBA c adv z.1 z.2).symm

end
end Hardness.FourToOne.Inner
