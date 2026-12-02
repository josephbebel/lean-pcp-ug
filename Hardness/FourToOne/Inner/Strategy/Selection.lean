import Hardness.FourToOne.Inner.Strategy.ListBounds
import Grassmann.Graph.Hyperplane

/-!
# Claim 6.58: Alice's choice of a list pair

The first event in the proof of Claim 6.58 of TR26-179 ("On the Hardness of 4-to-1 Games with
Perfect Completeness"). Given the advice subspace `Q`, Alice samples a subspace `Q' ≤ Q` of
codimension at most one uniformly (there are `2^{dim Q}` of them, `card_codim_one_pins`), and then
a uniform pair of `LIST_{Q'}^τ` of her table on her packet space, or the zero pair if that list is
empty (`intrinsicListSelection`). The draw depends only on Alice's packet and `Q`.

On an excellent tuple, the selected pair dominates Bob's pair `(f_B, W_B)` with probability at
least `2^{-q₀}·exp(-C q₀² ℓ₁)` (`prob_intrinsicListSelection_dominates_ge`); the second factor is
the list-size bound `card_intrinsic_LIST_le`.
-/

namespace Hardness.FourToOne.Inner
open Boolean Grassmann UniqueGames.DKKMS Probability
open scoped BigOperators Classical
noncomputable section

/-- Over `F₂`, the subspaces `Q' ≤ Q` of codimension at most one in `Q` are the kernels of the
functionals on `Q` (the zero functional giving `Q` itself), so there are `2^{dim Q}` of them. -/
theorem card_codim_one_pins {A : Type*} [AddCommGroup A] [Module F2 A]
    [Fintype A] (Q : Submodule F2 A) :
    Nat.card {Q' : Submodule F2 A // Q' ≤ Q ∧ relCodim Q Q' ≤ 1} =
      2 ^ Module.finrank F2 Q := by
  classical
  let pins := {Q' : Submodule F2 A // Q' ≤ Q ∧ relCodim Q Q' ≤ 1}
  let k : (Q →ₗ[F2] F2) → pins := fun f =>
    ⟨Submodule.map Q.subtype (LinearMap.ker f), Submodule.map_subtype_le _ _, by
      rw [relCodim, Submodule.finrank_map_subtype_eq]
      by_cases hf : f = 0
      · subst f
        rw [LinearMap.ker_zero, finrank_top]
        omega
      · have h := Grassmann.finrank_ker_add_one hf
        omega⟩
  have hk : Function.Bijective k := by
    constructor
    · intro f g h
      have hm := congrArg Subtype.val h
      have hker : LinearMap.ker f = LinearMap.ker g :=
        Submodule.map_injective_of_injective Q.injective_subtype hm
      by_cases hf : f = 0
      · rw [hf, LinearMap.ker_zero] at hker
        exact hf.trans (LinearMap.ker_eq_top.mp hker.symm).symm
      · exact Grassmann.eq_of_ker_eq_ker hf hker
    · intro T
      rcases eq_or_lt_of_le (Submodule.finrank_mono T.property.1) with heq | hlt
      · have hT : T.1 = Q := Submodule.eq_of_le_of_finrank_eq T.property.1 heq
        refine ⟨0, Subtype.ext ?_⟩
        change Submodule.map Q.subtype (LinearMap.ker (0 : Q →ₗ[F2] F2)) = T.1
        simpa only [LinearMap.ker_zero, Submodule.map_top, Submodule.range_subtype] using hT.symm
      · have hcd := T.property.2
        have hrank : Module.finrank F2 (Submodule.comap Q.subtype T.1) + 1 =
            Module.finrank F2 Q := by
          rw [(Submodule.comapSubtypeEquivOfLe T.property.1).finrank_eq]
          dsimp [relCodim] at hcd
          omega
        obtain ⟨f, _, hf⟩ := Grassmann.exists_ker_eq_of_finrank_add_one hrank
        refine ⟨f, Subtype.ext ?_⟩
        change Submodule.map Q.subtype (LinearMap.ker f) = T.1
        rw [hf, Submodule.map_comap_subtype, inf_eq_right.mpr T.property.1]
  rw [← Nat.card_congr (Equiv.ofBijective k hk)]
  exact Grassmann.card_dual rfl


variable {V : Type*} [Fintype V] [LinearOrder V]

/-- The uniform distribution on `LIST_{Q'}^τ` of Alice's row on her packet space, with zoom-in
`Q' ∩ 𝒱(ℰ)`; when the list is empty, the point mass at the zero function on `⊥`. -/
def intrinsicListDraw {C : ℝ} (P : Condition39 C) {H : Hypergraph3 V}
    (F : AliceTable3 H P.k P.t) (pa : AlicePacket3 H P.k P.t)
    (Q' : Submodule F2 (PacketVec V P.k P.t)) : FDist (Pair (alicePacketSpace pa)) := by
  classical
  let L := LIST P.ell₁ (2 * P.q₀) P.τ
    (Submodule.comap (alicePacketSpace pa).subtype Q') (aliceIntrinsicRow P.ell₁ F pa)
  exact if h : Nonempty L then
    let _ := h
    (FDist.uniform L).map Subtype.val
  else FDist.pure ⟨⊥, 0⟩

/-- For `Q' ≤ 𝒱(ℰ)` with `dim Q' ≤ q₀`, each member of `LIST_{Q'}^τ` is drawn by
`intrinsicListDraw` with probability at least `exp(-C q₀² ℓ₁)`, by the list-size bound
`card_intrinsic_LIST_le`. -/
theorem intrinsicListDraw_hit {C : ℝ} (P : Condition39 C) {H : Hypergraph3 V}
    (F : AliceTable3 H P.k P.t) (pa : AlicePacket3 H P.k P.t)
    (Q' : Submodule F2 (PacketVec V P.k P.t)) (hQA : Q' ≤ alicePacketSpace pa)
    (hQ : Module.finrank F2 Q' ≤ P.q₀) (p : Pair (alicePacketSpace pa))
    (hp : p ∈ LIST P.ell₁ (2 * P.q₀) P.τ
      (Submodule.comap (alicePacketSpace pa).subtype Q') (aliceIntrinsicRow P.ell₁ F pa)) :
    Real.exp (-(C * (P.q₀ : ℝ) ^ 2 * P.ell₁)) ≤
      dinProb (intrinsicListDraw P F pa Q') (fun z => z = p) := by
  classical
  let L := LIST P.ell₁ (2 * P.q₀) P.τ
    (Submodule.comap (alicePacketSpace pa).subtype Q') (aliceIntrinsicRow P.ell₁ F pa)
  have hne : Nonempty L := ⟨⟨p, hp⟩⟩
  unfold intrinsicListDraw
  rw [dite_eq_left hne, dinProb_map, dinProb, FDist.uniform_prob_eq_average_indicator]
  have he (z : L) : z.1 = p ↔ z = ⟨p, hp⟩ := by
    constructor
    · intro h
      exact Subtype.ext h
    · exact congrArg Subtype.val
  have hsum : (∑ z : L, if z.1 = p then (1 : ℝ) else 0) = 1 := by
    simp_rw [he]
    simp
  rw [hsum]
  apply exp_neg_le_one_div (by exact_mod_cast Fintype.card_pos)
  have hb := card_intrinsic_LIST_le P pa
    (Submodule.comap (alicePacketSpace pa).subtype Q')
    (by rw [(Submodule.comapSubtypeEquivOfLe hQA).finrank_eq]; exact hQ)
    (aliceIntrinsicRow P.ell₁ F pa)
  simpa only [Nat.card_eq_fintype_card] using hb

/-- Alice's two-stage draw: a uniform subspace `Q' ≤ Q` of codimension at most one in `Q`, then a
pair from `intrinsicListDraw` for `Q'`. It returns `Q'` together with the pair. -/
def intrinsicListSelection {C : ℝ} (P : Condition39 C) {H : Hypergraph3 V}
    (F : AliceTable3 H P.k P.t) (pa : AlicePacket3 H P.k P.t)
    (Q : Submodule F2 (PacketVec V P.k P.t)) :
    FDist (Submodule F2 (PacketVec V P.k P.t) × Pair (alicePacketSpace pa)) := by
  classical
  let I := {Q' : Submodule F2 (PacketVec V P.k P.t) // Q' ≤ Q ∧ relCodim Q Q' ≤ 1}
  have : Nonempty I := ⟨⟨Q, le_rfl, by simp⟩⟩
  exact (FDist.uniform I).bind fun i =>
    (intrinsicListDraw P F pa i.1).map (fun p => (i.1, p))

/-- The first event of Claim 6.58. If the tuple is excellent and Bob's choice on `(pb, Q)` is
`(f_B, W_B)`, with `dim Q ≤ q₀`, then with probability at least `2^{-q₀}·exp(-C q₀² ℓ₁)` the draw
`(Q', p)` of `intrinsicListSelection` has `p ∈ LIST_{Q'}^τ`, `W_B ⊆ p.W` and `p.g = f_B` on
`W_B`. -/
theorem prob_intrinsicListSelection_dominates_ge {C : ℝ} (P : Condition39 C)
    {H : Hypergraph3 V} (F : AliceTable3 H P.k P.t) (choice : BobChoice V P.k P.t)
    (pa : AlicePacket3 H P.k P.t) (pb : BobPacket3 V P.k P.t)
    (Q : Submodule F2 (PacketVec V P.k P.t)) (hQ : Module.finrank F2 Q ≤ P.q₀)
    (fB : PacketVec V P.k P.t →ₗ[F2] F2) (WB : Submodule F2 (PacketVec V P.k P.t))
    (hentry : choice pb Q = some (fB, WB))
    (hexc : IsExcellent3 P.ell₁ P.q₀ P.τ F choice pa pb Q) :
    ((2 : ℝ) ^ P.q₀)⁻¹ * Real.exp (-(C * (P.q₀ : ℝ) ^ 2 * P.ell₁)) ≤
      dinProb (intrinsicListSelection P F pa Q) (fun z =>
        z.2 ∈ LIST P.ell₁ (2 * P.q₀) P.τ (Submodule.comap (alicePacketSpace pa).subtype z.1)
          (aliceIntrinsicRow P.ell₁ F pa) ∧
        WB ≤ liftSub (alicePacketSpace pa) z.2.W ∧
        ∀ x : z.2.W, ((x : alicePacketSpace pa) : PacketVec V P.k P.t) ∈ WB →
          z.2.g x = fB ((x : alicePacketSpace pa) : PacketVec V P.k P.t)) := by
  classical
  obtain ⟨f, W, he, Q', hQQ, hcod, hQA, p, hp, hdom, hval⟩ := hexc
  have hpair := Prod.mk.inj (Option.some.inj (he.symm.trans hentry))
  rw [hpair.1, hpair.2] at hval
  rw [hpair.2] at hdom
  let I := {Q' : Submodule F2 (PacketVec V P.k P.t) // Q' ≤ Q ∧ relCodim Q Q' ≤ 1}
  let i : I := ⟨Q', hQQ, hcod⟩
  have : Nonempty I := ⟨i⟩
  let E (z : Submodule F2 (PacketVec V P.k P.t) × Pair (alicePacketSpace pa)) :=
    z.2 ∈ LIST P.ell₁ (2 * P.q₀) P.τ (Submodule.comap (alicePacketSpace pa).subtype z.1)
      (aliceIntrinsicRow P.ell₁ F pa) ∧
    WB ≤ liftSub (alicePacketSpace pa) z.2.W ∧
    ∀ x : z.2.W, ((x : alicePacketSpace pa) : PacketVec V P.k P.t) ∈ WB →
      z.2.g x = fB ((x : alicePacketSpace pa) : PacketVec V P.k P.t)
  have hhit : Real.exp (-(C * (P.q₀ : ℝ) ^ 2 * P.ell₁)) ≤
      dinProb ((intrinsicListDraw P F pa Q').map (fun p => (Q', p))) E := by
    rw [dinProb_map]
    apply (intrinsicListDraw_hit P F pa Q' hQA
      ((Submodule.finrank_mono hQQ).trans hQ) p hp).trans
    apply dinProb_mono
    intro p' heq
    subst p'
    exact ⟨hp, hdom, hval⟩
  have hweight : ((2 : ℝ) ^ P.q₀)⁻¹ ≤ ((FDist.uniform I).p i : ℝ) := by
    have hc : Fintype.card I = 2 ^ Module.finrank F2 Q := by
      rw [← Nat.card_eq_fintype_card]
      exact card_codim_one_pins Q
    simp only [FDist.uniform_apply, NNReal.coe_inv, hc,
      Nat.cast_pow, Nat.cast_ofNat, NNReal.coe_pow, NNReal.coe_ofNat]
    simpa only [one_div] using one_div_le_one_div_of_le
      (by positivity : 0 < (2 : ℝ) ^ Module.finrank F2 Q)
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hQ)
  change _ ≤ dinProb (intrinsicListSelection P F pa Q) E
  unfold intrinsicListSelection
  rw [dinProb_bind]
  apply (mul_le_mul hweight hhit (Real.exp_pos _).le (NNReal.coe_nonneg _)).trans
  exact Finset.single_le_sum
    (f := fun j : I => ((FDist.uniform I).p j : ℝ) *
      dinProb ((intrinsicListDraw P F pa j.1).map (fun p => (j.1, p))) E)
    (fun j _ => mul_nonneg (NNReal.coe_nonneg _) (dinProb_nonneg _ _)) (Finset.mem_univ i)


end
end Hardness.FourToOne.Inner
