import Hardness.FourToOne.Inner.EdgeAgreement

/-!
# Good tuples in the inner 4-to-1 game

Flag agreement, shadow estimates, and the good-tuple probability bound for `q₀ ≥ 2`.
-/

set_option synthInstance.maxSize 4000
noncomputable section
namespace Hardness.FourToOne.Inner
open scoped BigOperators Classical
open FourToOne.Middle FourToOne.Outer Probability Games
variable {V : Type*} [Fintype V] [LinearOrder V]

/-- For a Bob packet `pb` whose block `c` is short and an `(ℓ₁+1)`-dimensional `K`, the
conditional probability under `D_in^+` that Alice agrees with `f`, given Bob's question
`(pb, K)`, is at most the average over Alice packets `pa` (weighted by their conditional law
given Bob's packet `pb`) of the probability that `F[pa, L] = f|_L` for a uniform
`ℓ₁`-dimensional `L ⊆ K`. If the conditioning event is null the left side is `0`. -/
theorem dinCond_aliceQAgrees_le_packet_average
    (H : Hypergraph3 V) (k ell₁ ell₂ t s q₀ : ℕ)
    (hq₀ : q₀ ≤ 2*ell₁) (hell₁ : 1 ≤ ell₁) (β : NNReal) (hβ : β ≤ 1)
    [NeZero t] [Nonempty (EdgeChoice H k)]
    (F : AliceTable3 H k t) (f : PacketVec V k t →ₗ[ZMod 2] ZMod 2)
    (pb : BobPacket3 V k t) (c : Fin t) (hc : (pb.1 c).card ≠ 3*k)
    (K : Submodule (ZMod 2) (PacketVec V k t))
    (hK : Module.finrank (ZMod 2) K = ell₁+1) :
    dinCond (dInPlus H k ell₁ ell₂ t s q₀ hq₀ hell₁ β hβ)
        (fun z => z.2.2 = (pb.1,pb.2,K)) (fun z => AliceQAgrees F f z.1) ≤
      ∑ pa, dinCond (dInPlus H k ell₁ ell₂ t s q₀ hq₀ hell₁ β hβ)
        (fun z => bobPacket3 z.2.2 = pb) (fun z => alicePacket3 z.1 = pa) *
        finsetProb (grOf K ell₁) (AliceSubAgrees F pa f) := by
  classical
  let μ := dInPlus H k ell₁ ell₂ t s q₀ hq₀ hell₁ β hβ
  let Cnd := fun z : DinSample H k t => z.2.2 = (pb.1,pb.2,K)
  have hcond (z : DinSample H k t) :
      Cnd z ↔ bobPacket3 z.2.2 = pb ∧ z.2.2.2.2 = K := by
    simp only [Cnd, bobPacket3, Prod.ext_iff]
    tauto
  by_cases hpos : 0 < dinProb μ Cnd
  · have hpos' : 0 < dinProb μ (fun z => bobPacket3 z.2.2 = pb ∧ z.2.2.2.2 = K) := by
      rw [← dinProb_congr μ hcond]
      exact hpos
    have hmarg (pa : AlicePacket3 H k t) :
        dinCond μ Cnd (fun z => alicePacket3 z.1 = pa) =
        dinCond μ (fun z => bobPacket3 z.2.2 = pb) (fun z => alicePacket3 z.1 = pa) := by
      rw [dinCond_congr_cond μ hcond]
      exact dinCond_dInPlus_alicePacket_of_short H k ell₁ ell₂ t s q₀ hq₀ hell₁ β hβ
        pa pb c hc (fun _ _ K' => K' = K) hpos'
    have hrow (z : DinSample H k t) (pa : AlicePacket3 H k t)
        (hp : alicePacket3 z.1 = pa) :
        AliceQAgrees F f z.1 ↔ AliceSubAgrees F pa f z.1.2.2 := by
      rcases z with ⟨⟨Es,Us,L⟩,rest,c'⟩
      change (Es,Us) = pa at hp
      cases hp
      rfl
    have hnum : dinProb μ (fun z => Cnd z ∧ AliceQAgrees F f z.1) =
        ∑ pa, dinProb μ (fun z => alicePacket3 z.1 = pa ∧ Cnd z) *
          finsetProb (grOf K ell₁) (AliceSubAgrees F pa f) := by
      rw [← dinProb_fiberwise μ (fun z => Cnd z ∧ AliceQAgrees F f z.1)
        (fun z => alicePacket3 z.1)]
      refine Finset.sum_congr rfl fun pa _ => ?_
      calc
        _ = dinProb μ (fun z => alicePacket3 z.1 = pa ∧ Cnd z ∧
            AliceSubAgrees F pa f z.1.2.2) := dinProb_congr μ fun z => by
          constructor
          · rintro ⟨⟨hx,ha⟩,hp⟩
            exact ⟨hp,hx,(hrow z pa hp).mp ha⟩
          · rintro ⟨hp,hx,ha⟩
            exact ⟨⟨hx,(hrow z pa hp).mpr ha⟩,hp⟩
        _ = _ := dinProb_dInPlus_upper_lower H k ell₁ ell₂ t s q₀ hq₀ hell₁ β hβ
          pa (pb.1,pb.2,K) hK (AliceSubAgrees F pa f)
    apply le_of_eq
    calc
      _ = (∑ pa, dinProb μ (fun z => alicePacket3 z.1 = pa ∧ Cnd z) *
          finsetProb (grOf K ell₁) (AliceSubAgrees F pa f)) / dinProb μ Cnd :=
        congrArg (fun x => x / dinProb μ Cnd) hnum
      _ = ∑ pa, dinCond μ Cnd (fun z => alicePacket3 z.1 = pa) *
          finsetProb (grOf K ell₁) (AliceSubAgrees F pa f) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun pa _ => ?_
        unfold dinCond
        rw [dinProb_congr μ (fun z => show
          (alicePacket3 z.1 = pa ∧ Cnd z) ↔ (Cnd z ∧ alicePacket3 z.1 = pa) from and_comm)]
        ring
      _ = _ := by simp_rw [hmarg]; rfl
  · have hz : dinProb μ Cnd = 0 :=
      le_antisymm (not_lt.mp hpos) (dinProb_nonneg _ _)
    change dinProb μ _ / dinProb μ Cnd ≤ _
    rw [hz, div_zero]
    exact Finset.sum_nonneg fun pa _ =>
      mul_nonneg (dinCond_nonneg _ _ _) (finsetProb_nonneg _ _)

/-- **Equation (6.24) of TR26-179.** Let `(pb, Q)` be answerable using `(f, W)`, with block `c`
of `pb` short, and let `S` be the set of mixed-type spaces `K ∈ MGr(ℰ', ℓ₁+1, 2^{ℓ₁-1}s)` with
`Q ⊆ K ⊆ W`. Under `2^{-q₀}`-transferability, with `α = exp(-q₀⁵-q₀)`, if the event that Bob's
packet is `pb` and the sampled space is `Q` has positive probability, then conditionally on it,
with probability at least `α/2` the Alice packet satisfies: the
average over `K ∈ S` of the probability that a uniform hyperplane `L` of `K` has
`F[ℰ,𝒰,L] = f|_L` is at least `α/2`. -/
theorem AnswerableBobUsing.prob_packet_flagAgreement_ge {C : ℝ}
    (P : Condition39 C) {H : Hypergraph3 V} [NeZero P.t]
    [Nonempty (EdgeChoice H P.k)] (F : AliceTable3 H P.k P.t)
    (G : BobTable3 V P.k P.t) (μ : FDist (DinSample H P.k P.t))
    (hμ : μ = dInPlus H P.k P.ell₁ P.ell₂ P.t P.s P.q₀ P.q₀_le P.ell₁_pos
      (betaNN P) (betaNN_le_one P))
    (htr : Transferable3 μ F G ((2 : ℝ)^(-(P.q₀ : ℝ))))
    (pb : BobPacket3 V P.k P.t) (c : Fin P.t) (hc : (pb.1 c).card ≠ 3*P.k)
    (Q : Submodule (ZMod 2) (PacketVec V P.k P.t))
    (f : PacketVec V P.k P.t →ₗ[ZMod 2] ZMod 2)
    (W : Submodule (ZMod 2) (PacketVec V P.k P.t))
    (h : AnswerableBobUsing P.ell₁ P.s P.q₀ c G pb Q f W)
    (hpos : 0 < dinProb μ (fun z => bobPacket3 z.2.2 = pb ∧ z.2.1 = Q)) :
    let S := (mgrFinset (critOne c) pb.1 (P.ell₁+1) (2^(P.ell₁-1)*P.s)).filter
      (fun K => Q ≤ K ∧ K ≤ W)
    let α := Real.exp (-((P.q₀ : ℝ)^5) - (P.q₀ : ℝ))
    α/2 ≤ dinCond μ (fun z => bobPacket3 z.2.2 = pb ∧ z.2.1 = Q)
      (fun z => α/2 ≤ (∑ K ∈ S, finsetProb (grOf K P.ell₁)
        (AliceSubAgrees F (alicePacket3 z.1) f)) / (S.card : ℝ)) := by
  classical
  let S := (mgrFinset (critOne c) pb.1 (P.ell₁+1) (2^(P.ell₁-1)*P.s)).filter
    (fun K => Q ≤ K ∧ K ≤ W)
  let α := Real.exp (-((P.q₀ : ℝ)^5) - (P.q₀ : ℝ))
  let Cnd := fun z : DinSample H P.k P.t => bobPacket3 z.2.2 = pb ∧ z.2.1 = Q
  let p := fun pa : AlicePacket3 H P.k P.t =>
    dinCond μ Cnd (fun z => alicePacket3 z.1 = pa)
  let a := fun pa : AlicePacket3 H P.k P.t =>
    (∑ K ∈ S, finsetProb (grOf K P.ell₁) (AliceSubAgrees F pa f)) / (S.card : ℝ)
  have hp (pa : AlicePacket3 H P.k P.t) : p pa =
      dinCond μ (fun z => bobPacket3 z.2.2 = pb) (fun z => alicePacket3 z.1 = pa) := by
    dsimp only [p,Cnd]
    rw [hμ]
    exact dinCond_dInPlus_alicePacket_of_short H P.k P.ell₁ P.ell₂ P.t P.s P.q₀ P.q₀_le
      P.ell₁_pos (betaNN P) (betaNN_le_one P) pa pb c hc (fun _ Q' _ => Q' = Q)
      (by rw [← hμ]; exact hpos)
  have hkernel (K : Submodule (ZMod 2) (PacketVec V P.k P.t)) (hK : K ∈ S) :
      dinCond μ (fun z => z.2.2 = (pb.1,pb.2,K)) (fun z => AliceQAgrees F f z.1) ≤
      ∑ pa, p pa * finsetProb (grOf K P.ell₁) (AliceSubAgrees F pa f) := by
    have hm : MGr (critOne c) pb.1 (P.ell₁+1) (2^(P.ell₁-1)*P.s) K :=
      mem_mgrFinset.mp (Finset.mem_filter.mp hK).1
    have hdim := MGr.finrank_eq (Finset.singleton_nonempty c)
      (Nat.mul_pos (Nat.two_pow_pos _) P.s_pos) (Nat.succ_pos _) hm
    simp_rw [hp]
    rw [hμ]
    exact dinCond_aliceQAgrees_le_packet_average H P.k P.ell₁ P.ell₂ P.t P.s P.q₀
      P.q₀_le P.ell₁_pos (betaNN P) (betaNN_le_one P) F f pb c hc K hdim
  have hα : α ≤ (2 : ℝ)^(-(P.q₀ : ℝ)) * Real.exp (-((P.q₀ : ℝ)^5)) := by
    have hη : Real.exp (-(P.q₀ : ℝ)) ≤ (2 : ℝ)^(-(P.q₀ : ℝ)) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.exp_le_exp]
      have hl : Real.log 2 < 1 := by
        linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)]
      nlinarith [show 0 ≤ (P.q₀ : ℝ) by positivity]
    calc
      _ = Real.exp (-(P.q₀ : ℝ)) * Real.exp (-((P.q₀ : ℝ)^5)) := by
        dsimp only [α]
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hη (Real.exp_pos _).le
  have hmean : α ≤ ∑ pa, p pa * a pa := by
    calc
      _ ≤ (∑ K ∈ S, dinCond μ (fun z => z.2.2 = (pb.1,pb.2,K))
            (fun z => AliceQAgrees F f z.1)) / (S.card : ℝ) :=
        hα.trans (h.twoStage_agreement_ge P.ell₁ P.s P.q₀ c μ F G
          (by positivity) htr pb Q f W)
      _ ≤ (∑ K ∈ S, ∑ pa, p pa *
            finsetProb (grOf K P.ell₁) (AliceSubAgrees F pa f)) / (S.card : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun K hK => hkernel K hK)
          (Nat.cast_nonneg _)
      _ = _ := by
        rw [Finset.sum_comm, Finset.sum_div]
        refine Finset.sum_congr rfl fun pa _ => ?_
        rw [← Finset.mul_sum]
        dsimp only [a]
        ring
  have hpnn (pa : AlicePacket3 H P.k P.t) : 0 ≤ p pa := dinCond_nonneg _ _ _
  have hpsum : ∑ pa, p pa = 1 := sum_dinCond_fiberwise μ Cnd (fun z => alicePacket3 z.1) hpos
  have ha1 (pa : AlicePacket3 H P.k P.t) : a pa ≤ 1 := by
    have hs : (∑ K ∈ S, finsetProb (grOf K P.ell₁) (AliceSubAgrees F pa f)) ≤
        (S.card : ℝ) := by
      calc
        _ ≤ ∑ _K ∈ S, (1 : ℝ) :=
          Finset.sum_le_sum fun K _ => finsetProb_le_one _ _
        _ = _ := by simp
    by_cases hz : S.card = 0
    · simp only [a, hz, Nat.cast_zero, div_zero, zero_le_one]
    · exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz))).mpr hs
  let good : AlicePacket3 H P.k P.t → Prop := fun pa => α/2 ≤ a pa
  have hpoint (pa : AlicePacket3 H P.k P.t) :
      p pa * a pa ≤ (if good pa then p pa else 0) + α/2 * p pa := by
    by_cases hg : good pa
    · rw [ite_eq_left hg]
      have hmul := mul_le_mul_of_nonneg_left (ha1 pa) (hpnn pa)
      have hnonneg : 0 ≤ α/2 * p pa := mul_nonneg (by dsimp [α]; positivity) (hpnn pa)
      linarith
    · rw [ite_eq_right hg, zero_add]
      exact (mul_le_mul_of_nonneg_left (le_of_not_ge hg) (hpnn pa)).trans_eq (mul_comm _ _)
  have hsum := Finset.sum_le_sum (fun pa (_ : pa ∈ Finset.univ) => hpoint pa)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hpsum, mul_one,
    ← Finset.sum_filter] at hsum
  have hgood : ∑ pa ∈ Finset.univ.filter good, p pa =
      dinCond μ Cnd (fun z => good (alicePacket3 z.1)) :=
    sum_dinCond_fiberwise_filter μ Cnd (fun z => alicePacket3 z.1) good
  rw [hgood] at hsum
  change α/2 ≤ dinCond μ Cnd (fun z => good (alicePacket3 z.1))
  linarith

section FlagGeometry

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The uniform law on flag pairs `(L', L)` (an eligible upper space `L'` and a hyperplane `L`
of it) is the average over `L'` of the uniform hyperplane laws: every eligible `L'` has
dimension `d+1` and hence the same number of hyperplanes. -/
theorem finsetProb_flagPair_eq_average
    {t ℓ s d : ℕ} {c : Fin t} {Es : Fin t → Finset ι}
    (Q W : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)))
    (Ev : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)) → Prop) :
    finsetProb (flagPairFinset c Es ℓ s d Q W) (fun P => Ev P.2) =
      (∑ K ∈ upperShadowFinset c Es ℓ s d 1 Q W, finsetProb (grOf K d) Ev) /
      ((upperShadowFinset c Es ℓ s d 1 Q W).card : ℝ) := by
  classical
  let T := flagPairFinset c Es ℓ s d Q W
  let S := upperShadowFinset c Es ℓ s d 1 Q W
  let N := 2^(d+1)-1
  have hN (K : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) (hK : K ∈ S) :
      (grOf K d).card = N := by
    have hr := (mem_upperShadowFinset.mp hK).2.2.1
    have hh := card_grOf_succ_add_one hr
    dsimp [N]
    omega
  have hcount (R : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)) → Prop) :
      (T.filter (fun P => R P.2)).card = ∑ K ∈ S, ((grOf K d).filter R).card := by
    have hc := Finset.card_eq_sum_card_fiberwise (f := Prod.fst)
      (s := T.filter (fun P => R P.2)) (t := S)
      (fun P hP => (mem_flagPairFinset.mp (Finset.mem_filter.mp hP).1).1)
    rw [hc]
    refine Finset.sum_congr rfl fun K hK => ?_
    refine Finset.card_nbij' Prod.snd (fun L => (K,L)) ?_ ?_ ?_ ?_
    · intro P hP
      simp only [Finset.mem_coe, Finset.mem_filter] at hP
      obtain ⟨⟨hp,hR⟩,hPK⟩ := hP
      obtain ⟨-,hLK,hrL⟩ := mem_flagPairFinset.mp hp
      rw [hPK] at hLK
      exact Finset.mem_filter.mpr ⟨mem_grOf.mpr ⟨hLK,hrL⟩,hR⟩
    · intro L hL
      obtain ⟨hL,hR⟩ := Finset.mem_filter.mp hL
      obtain ⟨hLK,hrL⟩ := mem_grOf.mp hL
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨mem_flagPairFinset.mpr ⟨hK,hLK,hrL⟩,hR⟩,rfl⟩
    · intro P hP
      exact Prod.ext (Finset.mem_filter.mp hP).2.symm rfl
    · intro L _
      rfl
  have hcard : T.card = S.card * N := by
    have hh := hcount (fun _ => True)
    simp only [Finset.filter_true] at hh
    rw [hh, Finset.sum_congr rfl (fun K hK => hN K hK)]
    simp
  change finsetProb T _ = _
  rw [finsetProb_eq_card_div, hcount, hcard, Nat.cast_mul, Nat.cast_sum]
  have hrhs : (∑ K ∈ S, finsetProb (grOf K d) Ev) =
      (∑ K ∈ S, (((grOf K d).filter Ev).card : ℝ)) / (N : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun K hK => ?_
    rw [finsetProb_eq_card_div,hN K hK]
  rw [hrhs]
  ring

/-- **Pinning `L ∩ Q`.** If an event `Ev` has positive probability under the uniform flag-pair
law, there are `Q' ≤ Q` of codimension `b ≤ 1` in `Q` such that, under the shadow law
`shadowFinset c Es ℓ s d b Q Q' W` (which conditions on `L ∩ Q = Q'`), `Ev` has probability at
least `(1-ε)/(1+ε)` times its flag-pair probability, where `ε = epsExt (critOne c) Es (2^{2ℓ}s)
d (d+1) w` is the extension error of `Hardness.FourToOne.Inner.SaturatedCodes` (assumed `< 1`).
For `b = 1` the conditioned law is exactly uniform on the shadow; for `b = 0` the comparison uses
the two-sided multiplicity bound. -/
theorem exists_pinned_shadow_of_flag_prob
    {t ℓ s d w : ℕ} {c : Fin t} {Es : Fin t → Finset ι}
    {Q W : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    (hd2 : d + 1 ≤ 2 * ℓ) (hs : 0 < s) (hJuniv : critOne c ≠ Finset.univ)
    (hEs : ∀ j, (Es j).Nonempty)
    (hsw : w ≤ satMult (2 ^ (2 * ℓ) * s) (d + 1))
    (hn : ∀ c' ∈ critOne c, satMass (2 ^ (2 * ℓ) * s) (d + 1) ≤ (Es c').card)
    (heps : epsExt (critOne c) Es (2 ^ (2 * ℓ) * s) d (d + 1) w < 1)
    (hW : W ≤ packetSpace Es)
    (hcodim : Module.finrank (ZMod 2) W + w = Module.finrank (ZMod 2) (packetSpace Es))
    (Ev : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)) → Prop)
    (hpos : 0 < finsetProb (flagPairFinset c Es ℓ s d Q W) (fun P => Ev P.2)) :
    ∃ (Q' : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) (b : ℕ),
      b ≤ 1 ∧ Q' ≤ Q ∧ Module.finrank (ZMod 2) Q = Module.finrank (ZMod 2) Q' + b ∧
      ((1 - epsExt (critOne c) Es (2 ^ (2 * ℓ) * s) d (d + 1) w) /
        (1 + epsExt (critOne c) Es (2 ^ (2 * ℓ) * s) d (d + 1) w)) *
        finsetProb (flagPairFinset c Es ℓ s d Q W) (fun P => Ev P.2) ≤
        finsetProb (shadowFinset c Es ℓ s d b Q Q' W) Ev := by
  classical
  let T := flagPairFinset c Es ℓ s d Q W
  let g := fun P : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)) ×
      Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)) => P.2 ⊓ Q
  have hT : T.Nonempty := by
    by_contra hempty
    have hzero := Finset.not_nonempty_iff_eq_empty.mp hempty
    change 0 < finsetProb T _ at hpos
    rw [hzero, finsetProb_empty] at hpos
    exact (lt_irrefl 0) hpos
  obtain ⟨Q', hQ', hmax⟩ := Finset.exists_max_image (T.image g)
    (fun R => condProb T (fun P => g P = R) (fun P => Ev P.2))
    (hT.image g)
  have hbound : finsetProb T (fun P => Ev P.2) ≤
      condProb T (fun P => g P = Q') (fun P => Ev P.2) := by
    have hb := (finsetProb_bounds_of_fiberwise T g (fun P => Ev P.2) (fun _ => True)
      (L := 0) (by norm_num) (fun _ _ _ => trivial) (fun R hR _ => by
        rw [← condProb_eq_finsetProb]
        exact ⟨condProb_nonneg _ _ _, hmax R hR⟩)).2
    rw [finsetProb_true hT, mul_one] at hb
    exact hb
  obtain ⟨P,hP,hPg⟩ := Finset.mem_image.mp hQ'
  obtain ⟨hup,hLK,hrL⟩ := mem_flagPairFinset.mp hP
  obtain ⟨hQK,hKW,hrK,-⟩ := mem_upperShadowFinset.mp hup
  have hQ'Q : Q' ≤ Q := by rw [← hPg]; exact inf_le_right
  have hrInf := Submodule.finrank_mono hQ'Q
  have hrSup := Submodule.finrank_mono (sup_le hLK hQK)
  have hrMod := Submodule.finrank_sup_add_finrank_inf_eq P.2 Q
  change P.2 ⊓ Q = Q' at hPg
  rw [hPg,hrL] at hrMod
  rw [hrK] at hrSup
  let b := Module.finrank (ZMod 2) Q - Module.finrank (ZMod 2) Q'
  have hb : b ≤ 1 := by dsimp [b]; omega
  have hrank : Module.finrank (ZMod 2) Q = Module.finrank (ZMod 2) Q' + b := by
    dsimp [b]; omega
  refine ⟨Q',b,hb,hQ'Q,hrank,?_⟩
  interval_cases b
  · have hQQ' : Q' = Q := Submodule.eq_of_le_of_finrank_eq hQ'Q (by omega)
    rw [hQQ'] at hbound ⊢
    have hcmp := shadowUpperMultiplicity_b_zero (c := c) (Q := Q) hd2 hs hJuniv hEs
      hsw hn heps hW hcodim Ev
    have hnn := epsExt_nonneg (critOne c) Es (2 ^ (2 * ℓ) * s) d (d + 1) w
    rw [div_mul_eq_mul_div, div_le_iff₀ (show 0 <
      1 + epsExt (critOne c) Es (2 ^ (2 * ℓ) * s) d (d + 1) w by linarith)]
    change finsetProb T (fun P => Ev P.2) ≤
      condProb T (fun P => P.2 ⊓ Q = Q) (fun P => Ev P.2) at hbound
    exact (mul_le_mul_of_nonneg_left hbound (by linarith)).trans
      (hcmp.2.trans_eq (mul_comm _ _))
  · have heq := condProb_flagPair_eq_finsetProb_shadow (c := c) (Es := Es)
      (ℓ := ℓ) (s := s) (d := d) (hQK.trans hKW) hrank Ev
    change finsetProb T (fun P => Ev P.2) ≤
      condProb T (fun P => P.2 ⊓ Q = Q') (fun P => Ev P.2) at hbound
    rw [heq] at hbound
    have hnn := epsExt_nonneg (critOne c) Es (2 ^ (2 * ℓ) * s) d (d + 1) w
    have hcc : (1 - epsExt (critOne c) Es (2 ^ (2 * ℓ) * s) d (d + 1) w) /
        (1 + epsExt (critOne c) Es (2 ^ (2 * ℓ) * s) d (d + 1) w) ≤ 1 := by
      rw [div_le_one (show 0 < 1 +
        epsExt (critOne c) Es (2 ^ (2 * ℓ) * s) d (d + 1) w by linarith)]
      linarith
    exact (mul_le_of_le_one_left (finsetProb_nonneg _ _) hcc).trans hbound

end FlagGeometry

/-- Under Condition 3.9, if every block has at least `k` elements and `w ≤ q₀`, the one-step
extension error `epsExt (critOne c) Es (2^{2ℓ₁}s) ℓ₁ (ℓ₁+1) w` is less than `1/10`. -/
theorem epsExt_oneStep_lt_tenth {ι : Type*} [Fintype ι] [DecidableEq ι] {C : ℝ}
    (P : Condition39 C) (Es : Fin P.t → Finset ι) (c : Fin P.t) {w : ℕ}
    (hw : w ≤ P.q₀) (hcard : ∀ j, P.k ≤ (Es j).card) :
    epsExt (critOne c) Es (2^(2*P.ell₁)*P.s) P.ell₁ (P.ell₁+1) w < 1/10 := by
  classical
  have hlargeR : 40*(P.q₀ : ℝ) ≤ (P.ell₁ : ℝ) := by
    have hh := C_mul_q₀_le_ell₁ P
    nlinarith [P.hC, show 0 ≤ (P.q₀ : ℝ) by positivity]
  have hlarge : 40*P.q₀ ≤ P.ell₁ := by exact_mod_cast hlargeR
  have hsmin : P.q₀+5 ≤ P.s := by rw [P.s_eq]; have := P.q₀_pos; omega
  let R := 2^(2*P.ell₁)*P.s
  have hR : P.s ≤ R := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  have hfour : 4*R ≤ P.k := by
    have hh := two_pow_mul_s_le_k P
    rw [pow_add] at hh
    norm_num at hh
    simpa only [R, mul_assoc, mul_comm, mul_left_comm] using hh
  apply epsExt_lt_tenth (smin := P.q₀+5) (nmin := P.k) (Amax := 1) (wmax := P.q₀)
  · simp [critOne]
  · exact fun j _ => hcard j
  · omega
  · exact hw
  · rw [← shadowScale_eq_satMult P.ell₁ P.ell₁ 1 P.s (by have := P.ell₁_pos; omega)]
    exact hsmin.trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
  · norm_num only [Nat.cast_one, one_mul]
    rw [pow_add, div_mul_eq_div_div, div_self (by positivity : (2 : ℝ)^P.q₀ ≠ 0)]
    norm_num
  · have hq : P.q₀+7 ≤ P.s := by rw [P.s_eq]; have := P.q₀_pos; omega
    change R + P.q₀*1 + 7 ≤ P.k
    omega

/-- The last step of Claim 6.56 at a fixed Alice packet, for `q₀ ≥ 2`: if Equation (6.24)
holds (the average flag agreement is at least `exp(-q₀⁵-q₀)/2`), `W` lies in Bob's packet space
with codimension at most `q₀`, and every block of Bob's packet has at least `k` elements, then
`shadowGood` holds at the threshold `exp(-q₀⁶)`. -/
theorem shadowGood_of_flagAgreement_ge {C : ℝ}
    (P : Condition39 C) {H : Hypergraph3 V} (F : AliceTable3 H P.k P.t)
    (pa : AlicePacket3 H P.k P.t) (pb : BobPacket3 V P.k P.t) (c : Fin P.t)
    (Q W : Submodule (ZMod 2) (PacketVec V P.k P.t))
    (f : PacketVec V P.k P.t →ₗ[ZMod 2] ZMod 2)
    (hW : W ≤ bobPacketSpace pb) (hw : relCodim (bobPacketSpace pb) W ≤ P.q₀)
    (hcard : ∀ j, P.k ≤ (pb.1 j).card) (hq2 : 2 ≤ P.q₀)
    (hagr : Real.exp (-((P.q₀ : ℝ)^5) - (P.q₀ : ℝ))/2 ≤
      (∑ K ∈ (mgrFinset (critOne c) pb.1 (P.ell₁+1) (2^(P.ell₁-1)*P.s)).filter
        (fun K => Q ≤ K ∧ K ≤ W), finsetProb (grOf K P.ell₁) (AliceSubAgrees F pa f)) /
      (((mgrFinset (critOne c) pb.1 (P.ell₁+1) (2^(P.ell₁-1)*P.s)).filter
        (fun K => Q ≤ K ∧ K ≤ W)).card : ℝ)) :
    shadowGood c pb.1 P.ell₁ P.s Q W (alicePacketRow F pa) (f.domRestrict W)
      (Real.exp (-((P.q₀ : ℝ)^6))) := by
  classical
  let w := relCodim (bobPacketSpace pb) W
  let ε := epsExt (critOne c) pb.1 (2^(2*P.ell₁)*P.s) P.ell₁ (P.ell₁+1) w
  let Ev := TableAgrees (alicePacketRow F pa) (f.domRestrict W)
  have heps : ε < 1/10 := epsExt_oneStep_lt_tenth P pb.1 c hw hcard
  have hεnn : 0 ≤ ε := epsExt_nonneg _ _ _ _ _ _
  have hlevel : P.ell₁+1 ≤ 2*P.ell₁ := by have := P.ell₁_pos; omega
  have hscale : shadowScale P.ell₁ P.ell₁ 1 P.s = 2^(P.ell₁-1)*P.s := by
    unfold shadowScale
    congr 2
    have := P.ell₁_pos
    omega
  have hS : upperShadowFinset c pb.1 P.ell₁ P.s P.ell₁ 1 Q W =
      (mgrFinset (critOne c) pb.1 (P.ell₁+1) (2^(P.ell₁-1)*P.s)).filter
        (fun K => Q ≤ K ∧ K ≤ W) := by
    ext K
    rw [mem_upperShadowFinset,Finset.mem_filter,mem_mgrFinset,hscale]
    constructor
    · exact fun h => ⟨h.2.2.2,h.1,h.2.1⟩
    · rintro ⟨hK,hQK,hKW⟩
      exact ⟨hQK,hKW,MGr.finrank_eq (Finset.singleton_nonempty c)
        (Nat.mul_pos (Nat.two_pow_pos _) P.s_pos) (Nat.succ_pos _) hK,hK⟩
  have hrow (L : Submodule (ZMod 2) (PacketVec V P.k P.t)) (hLW : L ≤ W) :
      AliceSubAgrees F pa f L ↔ Ev L := by
    constructor
    · rintro ⟨g,hg,hgf⟩
      refine ⟨hLW,hg.trans (congrArg some (LinearMap.ext fun v => hgf v))⟩
    · rintro ⟨hLW',hrow⟩
      exact ⟨restrictFunctional hLW' (f.domRestrict W),hrow,fun _ => rfl⟩
  have hflag : Real.exp (-((P.q₀ : ℝ)^5) - (P.q₀ : ℝ))/2 ≤
      finsetProb (flagPairFinset c pb.1 P.ell₁ P.s P.ell₁ Q W) (fun p => Ev p.2) := by
    have heq : finsetProb (flagPairFinset c pb.1 P.ell₁ P.s P.ell₁ Q W)
        (fun p => AliceSubAgrees F pa f p.2) =
        finsetProb (flagPairFinset c pb.1 P.ell₁ P.s P.ell₁ Q W) (fun p => Ev p.2) := by
      apply finsetProb_congr
      intro p hp
      obtain ⟨hup,hLK,-⟩ := mem_flagPairFinset.mp hp
      exact hrow p.2 (hLK.trans (mem_upperShadowFinset.mp hup).2.1)
    rw [← heq, finsetProb_flagPair_eq_average,hS]
    exact hagr
  have hJuniv : critOne c ≠ Finset.univ := by
    intro hj
    have ht := congrArg Finset.card hj
    simp only [critOne,Finset.card_singleton,Finset.card_univ,Fintype.card_fin] at ht
    have htR : 1 < (P.t : ℝ) := by
      have hk : (0 : ℝ) < (P.k : ℝ) := by exact_mod_cast P.k_pos
      exact (Real.one_lt_exp_iff.mpr (mul_pos P.C_pos (pow_pos hk 4))).trans_le P.t_ge
    exact (ne_of_lt htR) (by exact_mod_cast ht)
  have hsw : w ≤ satMult (2^(2*P.ell₁)*P.s) (P.ell₁+1) := by
    rw [← shadowScale_eq_satMult P.ell₁ P.ell₁ 1 P.s hlevel,hscale]
    exact hw.trans ((q₀_le_ell₁ P).trans ((by rw [P.s_eq]; omega : P.ell₁ ≤ P.s).trans
      (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))))
  have hn : ∀ j ∈ critOne c, satMass (2^(2*P.ell₁)*P.s) (P.ell₁+1) ≤ (pb.1 j).card := by
    intro j _
    exact (satMass_le _ _).trans ((Nat.mul_le_mul_right P.s
      (Nat.pow_le_pow_right (by norm_num) (by omega))).trans
        ((two_pow_mul_s_le_k P).trans (hcard j)))
  have hcw : Module.finrank (ZMod 2) W + w =
      Module.finrank (ZMod 2) (packetSpace pb.1) :=
    Nat.add_sub_of_le (Submodule.finrank_mono hW)
  obtain ⟨Q',b,hb,hQ'Q,hrank,hpin⟩ := exists_pinned_shadow_of_flag_prob hlevel P.s_pos hJuniv
    (fun j => Finset.card_pos.mp (P.k_pos.trans_le (hcard j))) hsw hn
    (lt_trans heps (by norm_num)) hW hcw Ev (lt_of_lt_of_le (by positivity) hflag)
  have hcc : (1/2 : ℝ) ≤ (1-ε)/(1+ε) := by
    rw [le_div_iff₀ (show 0 < 1+ε by linarith)]
    linarith
  have hbudget : Real.exp (-((P.q₀ : ℝ)^6)) ≤
      Real.exp (-((P.q₀ : ℝ)^5) - (P.q₀ : ℝ))/4 := by
    have hqR : (2 : ℝ) ≤ (P.q₀ : ℝ) := by exact_mod_cast hq2
    have hq4 : (16 : ℝ) ≤ (P.q₀ : ℝ)^4 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hqR 4)
    have hd : (3 : ℝ) ≤ (P.q₀ : ℝ)^6 - (P.q₀ : ℝ)^5 - (P.q₀ : ℝ) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hq4) (show 0 ≤ (P.q₀ : ℝ) by positivity),
        mul_nonneg (pow_nonneg (show 0 ≤ (P.q₀ : ℝ) by positivity) 5)
          (show 0 ≤ (P.q₀ : ℝ)-2 by linarith)]
    have he4 : (4 : ℝ) ≤ Real.exp ((P.q₀ : ℝ)^6 - (P.q₀ : ℝ)^5 - (P.q₀ : ℝ)) := by
      linarith [Real.add_one_le_exp ((P.q₀ : ℝ)^6 - (P.q₀ : ℝ)^5 - (P.q₀ : ℝ))]
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
    calc
      _ ≤ Real.exp (-((P.q₀ : ℝ)^6)) *
          Real.exp ((P.q₀ : ℝ)^6 - (P.q₀ : ℝ)^5 - (P.q₀ : ℝ)) :=
        mul_le_mul_of_nonneg_left he4 (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  refine ⟨Q',b,hb,hQ'Q,hrank,hbudget.trans ?_⟩
  refine le_trans ?_ hpin
  calc
    _ = (1/2 : ℝ) * (Real.exp (-((P.q₀ : ℝ)^5) - (P.q₀ : ℝ))/2) := by ring
    _ ≤ ((1-ε)/(1+ε)) * finsetProb
        (flagPairFinset c pb.1 P.ell₁ P.s P.ell₁ Q W) (fun p => Ev p.2) :=
      mul_le_mul hcc hflag (by positivity) (by linarith)

/-- The numerical step closing Claim 6.56: for `a ≤ 7` and `b ≥ 1/10`,
`exp(-(a+b)ℓ₁²) ≤ (exp(-q₀⁵-q₀)/2) · (exp(-aℓ₁²) - exp(-k^{1/4}))` under Condition 3.9. -/
theorem exp_increment_le_flagMass_after_noShort {C : ℝ} (P : Condition39 C)
    (a : ℝ) (ha : a ≤ 7) (b : ℝ) (hb : (1/10 : ℝ) ≤ b) :
    Real.exp (-(a+b)*(P.ell₁ : ℝ)^2) ≤
      (Real.exp (-((P.q₀ : ℝ)^5) - (P.q₀ : ℝ))/2) *
      (Real.exp (-a*(P.ell₁ : ℝ)^2) - Real.exp (-((P.k : ℝ)^((1 : ℝ)/4)))) := by
  have hℓ : (1 : ℝ) ≤ (P.ell₁ : ℝ) := by exact_mod_cast P.ell₁_pos
  have h40 : 40*(P.ell₁ : ℝ)^2 ≤ (P.ell₂ : ℝ) := by
    nlinarith [P.ell₂_ge,P.hC,P.ell₁_le_q₂,sq_nonneg ((P.q₂ : ℝ)-(P.ell₁ : ℝ))]
  have hk : Real.exp (Real.exp (P.ell₂ : ℝ)) ≤ (P.k : ℝ) := by
    have hone : (1 : ℝ) ≤ P.ε ^ (-C) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos P.ε_pos P.ε_lt_one.le (by linarith [P.C_pos])
    nlinarith [P.k_ge,Real.exp_pos (Real.exp (P.ell₂ : ℝ))]
  have hroot : Real.exp (Real.exp (P.ell₂ : ℝ) * ((1 : ℝ)/4)) ≤
      (P.k : ℝ)^((1 : ℝ)/4) := by
    rw [Real.exp_mul]
    exact Real.rpow_le_rpow (by positivity) hk (by norm_num)
  have hrootlow : (a+1)*(P.ell₁ : ℝ)^2+1 ≤ (P.k : ℝ)^((1 : ℝ)/4) := by
    have he := Real.add_one_le_exp (P.ell₂ : ℝ)
    have he2 := Real.add_one_le_exp (Real.exp (P.ell₂ : ℝ)*((1 : ℝ)/4))
    nlinarith [mul_le_mul_of_nonneg_right ha (sq_nonneg (P.ell₁ : ℝ))]
  have hsmall : Real.exp (-((P.k : ℝ)^((1 : ℝ)/4))) ≤
      Real.exp (-a*(P.ell₁ : ℝ)^2)/2 := by
    have h2 : (2 : ℝ) ≤ Real.exp ((P.ell₁ : ℝ)^2+1) := by
      linarith [Real.add_one_le_exp ((P.ell₁ : ℝ)^2+1),sq_nonneg (P.ell₁ : ℝ)]
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    calc
      _ ≤ Real.exp (-((a+1)*(P.ell₁ : ℝ)^2+1))*2 :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
      _ ≤ Real.exp (-((a+1)*(P.ell₁ : ℝ)^2+1)) * Real.exp ((P.ell₁ : ℝ)^2+1) :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hq1 : (1 : ℝ) ≤ (P.q₀ : ℝ) := by exact_mod_cast P.q₀_pos
  have hq5 : (P.q₀ : ℝ)^5 ≤ (P.q₀ : ℝ)^7 := pow_le_pow_right₀ hq1 (by norm_num)
  have hq7 : (1 : ℝ) ≤ (P.q₀ : ℝ)^7 := one_le_pow₀ hq1
  have hq : (P.q₀ : ℝ) ≤ (P.q₀ : ℝ)^7 := le_self_pow₀ hq1 (by norm_num)
  have hbl := mul_le_mul_of_nonneg_right hb (sq_nonneg (P.ell₁ : ℝ))
  have hd : (3 : ℝ) ≤ b*(P.ell₁ : ℝ)^2 - (P.q₀ : ℝ)^5 - (P.q₀ : ℝ) := by
    have hh := Params67.mul_q₀_pow_seven_le_ell₁ P
    nlinarith
  have h4 : (4 : ℝ) ≤ Real.exp (b*(P.ell₁ : ℝ)^2 - (P.q₀ : ℝ)^5 - (P.q₀ : ℝ)) := by
    linarith [Real.add_one_le_exp (b*(P.ell₁ : ℝ)^2 - (P.q₀ : ℝ)^5 - (P.q₀ : ℝ))]
  have hmain : Real.exp (-(a+b)*(P.ell₁ : ℝ)^2) ≤
      Real.exp (-((P.q₀ : ℝ)^5) - (P.q₀ : ℝ)) * Real.exp (-a*(P.ell₁ : ℝ)^2)/4 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
    calc
      _ ≤ Real.exp (-(a+b)*(P.ell₁ : ℝ)^2) *
          Real.exp (b*(P.ell₁ : ℝ)^2 - (P.q₀ : ℝ)^5 - (P.q₀ : ℝ)) :=
        mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add,← Real.exp_add]; congr 1; ring
  refine hmain.trans ?_
  have hh := mul_le_mul_of_nonneg_left
    (show Real.exp (-a*(P.ell₁ : ℝ)^2)/2 ≤ Real.exp (-a*(P.ell₁ : ℝ)^2) -
      Real.exp (-((P.k : ℝ)^((1 : ℝ)/4))) by linarith)
    (show 0 ≤ Real.exp (-((P.q₀ : ℝ)^5) - (P.q₀ : ℝ))/2 by positivity)
  nlinarith

/-- **Claim 6.56 for `q₀ ≥ 2`, with a general exponent.** Under `2^{-q₀}`-transferability, if
answerable Bob questions have probability at least `exp(-aℓ₁²)` with `a ≤ 7`, then good tuples
(with respect to the completed choice table `completeBobChoice`) have probability at least
`exp(-(a+b)ℓ₁²)` for every `b ≥ 1/10`. -/
theorem prob_isGood3_ge_of_two_le_q₀ {C : ℝ} (P : Condition39 C)
    {H : Hypergraph3 V} [NeZero P.t] [Nonempty (EdgeChoice H P.k)]
    (F : AliceTable3 H P.k P.t) (G : BobTable3 V P.k P.t) (𝒢 : BobChoice V P.k P.t)
    (μ : FDist (DinSample H P.k P.t))
    (hμ : μ = dInPlus H P.k P.ell₁ P.ell₂ P.t P.s P.q₀ P.q₀_le P.ell₁_pos
      (betaNN P) (betaNN_le_one P))
    (htr : Transferable3 μ F G ((2 : ℝ)^(-(P.q₀ : ℝ)))) (hq2 : 2 ≤ P.q₀)
    (a : ℝ) (ha : a ≤ 7)
    (b : ℝ) (hb : (1/10 : ℝ) ≤ b)
    (hans : Real.exp (-a*(P.ell₁ : ℝ)^2) ≤ dinProb μ (fun z => ∃ c : Fin P.t,
      AnswerableBob P.ell₁ P.s P.q₀ c G (bobPacket3 z.2.2) z.2.1)) :
    Real.exp (-(a+b)*(P.ell₁ : ℝ)^2) ≤ dinProb μ (fun z => ∃ c : Fin P.t,
      IsGood3 P.ell₁ P.s P.q₀ c F G (completeBobChoice P.ell₁ P.s P.q₀ G 𝒢)
        (alicePacket3 z.1) (bobPacket3 z.2.2) z.2.1) := by
  classical
  let B := BobPacket3 V P.k P.t × Submodule (ZMod 2) (PacketVec V P.k P.t)
  let bOf := fun z : DinSample H P.k P.t => ((bobPacket3 z.2.2,z.2.1) : B)
  let Ans := fun b : B => ∃ c : Fin P.t, AnswerableBob P.ell₁ P.s P.q₀ c G b.1 b.2
  let Short := fun b : B => ∃ c : Fin P.t, (b.1.1 c).card ≠ 3*P.k
  let Safe := fun b : B => Ans b ∧ Short b
  let : DecidablePred Safe := fun b => Classical.propDecidable (Safe b)
  let Good := fun z : DinSample H P.k P.t => ∃ c : Fin P.t,
    IsGood3 P.ell₁ P.s P.q₀ c F G (completeBobChoice P.ell₁ P.s P.q₀ G 𝒢)
      (alicePacket3 z.1) (bobPacket3 z.2.2) z.2.1
  let γ := Real.exp (-((P.q₀ : ℝ)^5) - (P.q₀ : ℝ))/2
  have hcond (b : B) (hb : Safe b) (hpos : 0 < dinProb μ (fun z => bOf z = b)) :
      γ ≤ dinCond μ (fun z => bOf z = b) Good := by
    rcases b with ⟨pb,Q⟩
    obtain ⟨c,hc⟩ := hb.2
    obtain ⟨f,W,hchoice,husing⟩ := completeBobChoice_spec_of_short P.ell₁ P.s P.q₀ G 𝒢
      pb Q c hc hb.1
    have heq (z : DinSample H P.k P.t) :
        bOf z = (pb,Q) ↔ bobPacket3 z.2.2 = pb ∧ z.2.1 = Q := Prod.ext_iff
    have hposC : 0 < dinProb μ (fun z => bobPacket3 z.2.2 = pb ∧ z.2.1 = Q) := by
      rw [← dinProb_congr μ heq]
      exact hpos
    have hcard : ∀ j, P.k ≤ (pb.1 j).card := by
      have hp := hpos
      rw [dinProb_eq_sum,Finset.sum_pos_iff_of_nonneg] at hp
      · obtain ⟨z,-,hz⟩ := hp
        split_ifs at hz with hzB
        · have hz0 : μ.p z ≠ 0 := by exact_mod_cast ne_of_gt hz
          have hpb := (heq z).mp hzB
          intro j
          have hh := card_packet_ge_of_mem_support_dInPlus H P.k P.ell₁ P.ell₂ P.t P.s
            P.q₀ P.q₀_le P.ell₁_pos (betaNN P) (betaNN_le_one P) z
            (by rw [← hμ]; exact hz0) j
          rw [hpb.1] at hh
          exact hh
        · exact (lt_irrefl 0 hz).elim
      · intro z _
        split_ifs <;> positivity
    have h24 := husing.prob_packet_flagAgreement_ge P F G μ hμ htr pb c hc Q f W hposC
    rw [dinCond_congr_cond μ heq]
    refine h24.trans ?_
    unfold dinCond
    apply div_le_div_of_nonneg_right _ (dinProb_nonneg _ _)
    have hsupport (E : DinSample H P.k P.t → Prop) :
        dinProb μ E = dinProb μ (fun z => μ.p z ≠ 0 ∧ E z) :=
      dinProb_congr_support μ fun z hz => ⟨fun h => ⟨hz,h⟩,fun h => h.2⟩
    rw [hsupport]
    apply dinProb_mono
    rintro z ⟨hz,⟨⟨hpb,hQ⟩,hagr⟩⟩
    have hsets := criticalPacketSets_of_mem_support_dInPlus H P.k P.ell₁ P.ell₂ P.t P.s
      P.q₀ P.q₀_le P.ell₁_pos (betaNN P) (betaNN_le_one P) z (by rw [← hμ]; exact hz)
    have hsource : CriticalPacketSets c
        (fun j => (tripledOf ((alicePacket3 z.1).1 j)).carrier) pb.1 := by
      refine ⟨?_,?_⟩
      · rw [← hpb]
        exact hsets.1
      · intro j hj
        apply Finset.eq_of_subset_of_card_le
        · rw [← hpb]
          exact hsets.1 j
        · rw [Tripled.card_carrier,tripledOf_numTriples,husing.2.1 j hj]
    refine ⟨⟨hpb,hQ⟩,?_⟩
    change ∃ c, IsGood3 P.ell₁ P.s P.q₀ c F G
      (completeBobChoice P.ell₁ P.s P.q₀ G 𝒢) (alicePacket3 z.1) (bobPacket3 z.2.2) z.2.1
    rw [hpb,hQ]
    exact ⟨c,f,W,hchoice,husing,hsource,hcard,shadowGood_of_flagAgreement_ge P F (alicePacket3 z.1) pb c Q W f
      husing.2.2.1 husing.2.2.2.1 hcard hq2 hagr⟩
  have hbad : dinProb μ (fun z => ¬ Short (bOf z)) ≤ Real.exp (-((P.k : ℝ)^((1 : ℝ)/4))) := by
    rw [dinProb_congr μ (fun z => show (¬ Short (bOf z)) ↔
      (∀ j, ((bobPacket3 z.2.2).1 j).card = 3*P.k) from by
        simp only [Short,bOf,not_exists,not_not]),hμ]
    exact dinProb_dInPlus_no_short_le P
  have hmass : Real.exp (-a*(P.ell₁ : ℝ)^2) - Real.exp (-((P.k : ℝ)^((1 : ℝ)/4))) ≤
      dinProb μ (fun z => Safe (bOf z)) := by
    have hs := ProbAux.prob_split_and μ (fun z => Ans (bOf z)) (fun z => Short (bOf z))
    have hm := dinProb_mono μ (E := fun z => Ans (bOf z) ∧ ¬ Short (bOf z))
      (F := fun z => ¬ Short (bOf z)) (fun _ h => h.2)
    change Real.exp (-a*(P.ell₁ : ℝ)^2) ≤ dinProb μ (fun z => Ans (bOf z)) at hans
    change _ ≤ dinProb μ (fun z => Ans (bOf z) ∧ Short (bOf z))
    linarith
  have hpoint (b : B) :
      γ*(if Safe b then dinProb μ (fun z => bOf z = b) else 0) ≤
        dinProb μ (fun z => bOf z = b ∧ Good z) := by
    by_cases hb : Safe b
    · rw [ite_eq_left hb]
      by_cases hp : 0 < dinProb μ (fun z => bOf z = b)
      · exact ProbAux.mul_prob_le_of_le_cond μ (hcond b hb hp)
      · have hz : dinProb μ (fun z => bOf z = b) = 0 :=
          le_antisymm (not_lt.mp hp) (dinProb_nonneg _ _)
        rw [hz,mul_zero]
        exact dinProb_nonneg _ _
    · rw [ite_eq_right hb,mul_zero]
      exact dinProb_nonneg _ _
  have hsafeMass : ∑ b ∈ Finset.univ.filter Safe, dinProb μ (fun z => bOf z = b) =
      dinProb μ (fun z => Safe (bOf z)) := by
    simpa only [true_and] using dinProb_fiberwise_filter μ (fun _ => True) bOf Safe
  have hsum := Finset.sum_le_sum (fun b (_ : b ∈ Finset.univ) => hpoint b)
  rw [← Finset.mul_sum,← Finset.sum_filter,hsafeMass,ProbAux.prob_fiberwise] at hsum
  exact (exp_increment_le_flagMass_after_noShort P a ha b hb).trans
    ((mul_le_mul_of_nonneg_left hmass (by positivity)).trans hsum)

/-- The critical-index error term of Claim 6.57,
`(3k+1) · ⌈exp(10k⁴)⌉ · 2^{18k²ℓ₁} / t`: a bound on the probability that the sampled critical
index is one at which some good tuple fails to be excellent. -/
def excellentCriticalIndexError {C : ℝ} (P : Condition39 C) : ℝ :=
  ((3*P.k+1 : ℕ) : ℝ) * (⌈Real.exp (10*(P.k : ℝ)^4)⌉₊ : ℝ) *
    (2 : ℝ)^(18*P.k^2*P.ell₁) / (P.t : ℝ)

/-- **The error bound in Claim 6.57.** The probability that a tuple is good but not excellent
is at most `excellentCriticalIndexError P + exp(-k^{1/4})`: the first term bounds the event that
the critical index is a bad one, the second the probability that no block of Bob's packet was
thinned. No lower bound on the good mass is assumed. -/
theorem prob_good_not_excellent_le {C : ℝ} (P : Condition39 C) {H : Hypergraph3 V} [NeZero P.t]
    [Nonempty (EdgeChoice H P.k)] (hq₀ : P.q₀ ≤ 2 * P.ell₁)
    (F : AliceTable3 H P.k P.t) (G : BobTable3 V P.k P.t) (𝒢 : BobChoice V P.k P.t)
    (μ : FDist (DinSample H P.k P.t))
    (hμ : μ = dInPlus H P.k P.ell₁ P.ell₂ P.t P.s P.q₀ hq₀ P.ell₁_pos
      (betaNN P) (betaNN_le_one P)) :
    dinProb μ (fun z => (∃ c : Fin P.t,
      IsGood3 P.ell₁ P.s P.q₀ c F G 𝒢
        (alicePacket3 z.1) (bobPacket3 z.2.2) z.2.1) ∧
      ¬ IsExcellent3 P.ell₁ P.q₀ P.τ F 𝒢
        (alicePacket3 z.1) (bobPacket3 z.2.2) z.2.1) ≤
      excellentCriticalIndexError P + Real.exp (-((P.k : ℝ)^((1 : ℝ)/4))) := by
  classical
  have hbadCritical (pa : AlicePacket3 H P.k P.t)
      (Q : Submodule (ZMod 2) (PacketVec V P.k P.t)) :=
    card_badCritical_le P F G 𝒢 pa Q
  have hpacketBad (pa : AlicePacket3 H P.k P.t) :
      packetAdviceProb P pa (fun w A => w.1 ∈ Finset.univ.filter
        (fun c : Fin P.t => ∃ pb : BobPacket3 V P.k P.t,
          IsGood3 P.ell₁ P.s P.q₀ c F G 𝒢 pa pb
            (sigmaSub w.1 P.ell₁ P.s P.q₀ hq₀ A) ∧
          ¬IsExcellent3 P.ell₁ P.q₀ P.τ F 𝒢 pa pb
            (sigmaSub w.1 P.ell₁ P.s P.q₀ hq₀ A))) ≤
        packetMass P pa * (excellentCriticalIndexError P) := by
    let S (x : Fin P.t → Fin (2*P.ell₁) →
        F2Vec (VertexIndex V P.k × VertexIndex V P.k)) :=
      Finset.univ.filter (fun c : Fin P.t => ∃ pb : BobPacket3 V P.k P.t,
        IsGood3 P.ell₁ P.s P.q₀ c F G 𝒢 pa pb (sigmaOfTuple (truncTuple hq₀ x)) ∧
          ¬IsExcellent3 P.ell₁ P.q₀ P.τ F 𝒢 pa pb (sigmaOfTuple (truncTuple hq₀ x)))
    have hs (x) : ((S x).card : ℝ) ≤
        ((3*P.k+1)*⌈Real.exp (10*(P.k : ℝ)^4)⌉₊ : ℕ) := by
      exact_mod_cast hbadCritical pa (sigmaOfTuple (truncTuple hq₀ x))
    have hh := packetAdviceProb_critical_section_le P pa S _ hs
    have heq : packetAdviceProb P pa (fun w A => w.1 ∈ Finset.univ.filter
        (fun c : Fin P.t => ∃ pb : BobPacket3 V P.k P.t,
          IsGood3 P.ell₁ P.s P.q₀ c F G 𝒢 pa pb
            (sigmaSub w.1 P.ell₁ P.s P.q₀ hq₀ A) ∧
          ¬IsExcellent3 P.ell₁ P.q₀ P.τ F 𝒢 pa pb
            (sigmaSub w.1 P.ell₁ P.s P.q₀ hq₀ A))) =
        packetAdviceProb P pa (fun w A => w.1 ∈ S (effTensor w.1 P.s A)) := by
      apply packetAdviceProb_congr
      intro w A
      simp only [S,sigmaSub_eq_sigmaOfTuple]
    rw [heq]
    simpa only [excellentCriticalIndexError,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
      Nat.cast_ofNat] using hh
  let BadIndex (z : DinSample H P.k P.t) := z.critical ∈ Finset.univ.filter
    (fun c : Fin P.t => ∃ pb : BobPacket3 V P.k P.t,
      IsGood3 P.ell₁ P.s P.q₀ c F G 𝒢 (alicePacket3 z.1) pb z.2.1 ∧
        ¬IsExcellent3 P.ell₁ P.q₀ P.τ F 𝒢 (alicePacket3 z.1) pb z.2.1)
  have hglobalBad :
      dinProb μ BadIndex ≤ excellentCriticalIndexError P := by
    have hfiber (pa : AlicePacket3 H P.k P.t) :
        dinProb μ (fun z => alicePacket3 z.1 = pa ∧ BadIndex z) ≤
          dinProb μ (fun z => alicePacket3 z.1 = pa) *
            (excellentCriticalIndexError P) := by
      let B (z : DinSample H P.k P.t) := z.critical ∈ Finset.univ.filter
        (fun c : Fin P.t => ∃ pb : BobPacket3 V P.k P.t,
          IsGood3 P.ell₁ P.s P.q₀ c F G 𝒢 pa pb z.2.1 ∧
            ¬IsExcellent3 P.ell₁ P.q₀ P.τ F 𝒢 pa pb z.2.1)
      have he : dinProb μ (fun z => alicePacket3 z.1 = pa ∧ BadIndex z) =
          dinProb μ (fun z => alicePacket3 z.1 = pa ∧ B z) := by
        apply dinProb_congr
        intro z
        constructor
        · rintro ⟨hpa,hb⟩
          exact ⟨hpa,by simpa only [BadIndex,B,hpa] using hb⟩
        · rintro ⟨hpa,hb⟩
          exact ⟨hpa,by simpa only [BadIndex,B,hpa] using hb⟩
      have hmass : dinProb μ (fun z => alicePacket3 z.1 = pa) =
          ((FDist.pi fun _ : Fin P.t => FDist.uniform (EdgeChoice H P.k)).p pa.1 : ℝ) *
            packetMass P pa := by
        calc _ = dinProb μ (fun z => alicePacket3 z.1 = pa ∧ True) :=
               dinProb_congr μ fun z => by tauto
             _ = _ := by
               rw [hμ,dinProb_dInPlus_eq_packetAdviceProb P hq₀ pa (fun _ => True),
                 packetAdviceProb_true]
      rw [he,hμ,dinProb_dInPlus_eq_packetAdviceProb P hq₀ pa B,← hμ,hmass,mul_assoc]
      exact mul_le_mul_of_nonneg_left (hpacketBad pa) (NNReal.coe_nonneg _)
    have hmass1 : ∑ pa : AlicePacket3 H P.k P.t,
        dinProb μ (fun z => alicePacket3 z.1 = pa) = 1 := by
      have hh := ProbAux.prob_fiberwise μ (fun _ => True) (fun z => alicePacket3 z.1)
      simpa only [and_true,dinProb_true_eq_one] using hh
    have hh := Finset.sum_le_sum (fun pa (_ : pa ∈ Finset.univ) => hfiber pa)
    rw [ProbAux.prob_fiberwise,← Finset.sum_mul,hmass1,one_mul] at hh
    exact hh
  let Good (z : DinSample H P.k P.t) := ∃ c : Fin P.t,
    IsGood3 P.ell₁ P.s P.q₀ c F G 𝒢 (alicePacket3 z.1) (bobPacket3 z.2.2) z.2.1
  let Excellent (z : DinSample H P.k P.t) :=
    IsExcellent3 P.ell₁ P.q₀ P.τ F 𝒢 (alicePacket3 z.1) (bobPacket3 z.2.2) z.2.1
  let Full (z : DinSample H P.k P.t) := ∀ j, ((bobPacket3 z.2.2).1 j).card = 3*P.k
  have hfull : dinProb μ Full ≤ Real.exp (-((P.k : ℝ)^((1 : ℝ)/4))) := by
    rw [hμ]
    exact dinProb_dInPlus_no_short_le P
  have hshortBad : dinProb μ (fun z => (Good z ∧ ¬Excellent z) ∧ ¬Full z) ≤
      dinProb μ BadIndex := by
    have he : dinProb μ (fun z => (Good z ∧ ¬Excellent z) ∧ ¬Full z) =
        dinProb μ (fun z => μ.p z ≠ 0 ∧ ((Good z ∧ ¬Excellent z) ∧ ¬Full z)) :=
      dinProb_congr_support μ fun z hz => ⟨fun h => ⟨hz,h⟩,fun h => h.2⟩
    rw [he]
    apply dinProb_mono μ
    rintro z ⟨hz,⟨⟨⟨c,hgoodc⟩,hnot⟩,hshort⟩⟩
    obtain ⟨j,hj⟩ : ∃ j, ((bobPacket3 z.2.2).1 j).card ≠ 3*P.k := by
      simpa only [Full,not_forall] using hshort
    obtain ⟨f,W,hchoice,husing,hpack,hsize,hshadow⟩ := hgoodc
    have hjc : j = c := by
      by_contra hn
      exact hj (husing.2.1 j hn)
    have hc : z.critical = c :=
      (critical_eq_of_short_packet H P.k P.ell₁ P.ell₂ P.t P.s P.q₀ hq₀
        P.ell₁_pos (betaNN P) (betaNN_le_one P) z (by rwa [← hμ]) j hj).trans hjc
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,bobPacket3 z.2.2,
      by simpa only [hc] using (show IsGood3 P.ell₁ P.s P.q₀ c F G 𝒢
        (alicePacket3 z.1) (bobPacket3 z.2.2) z.2.1 from
          ⟨f,W,hchoice,husing,hpack,hsize,hshadow⟩),hnot⟩
  have hsplitBad := ProbAux.prob_split_and μ (fun z => Good z ∧ ¬Excellent z) Full
  have hbadFull := dinProb_mono μ
    (E := fun z => (Good z ∧ ¬Excellent z) ∧ Full z) (F := Full) (fun _ h => h.2)
  have hbad : dinProb μ (fun z => Good z ∧ ¬Excellent z) ≤
      excellentCriticalIndexError P + Real.exp (-((P.k : ℝ)^((1 : ℝ)/4))) := by
    linarith [hglobalBad,hshortBad,hbadFull,hfull]
  exact hbad

/-- Under Condition 3.9 the two error terms of Claim 6.57 together are at most
`exp(-8ℓ₁²)/2`, each being at most `exp(-8ℓ₁²)/4`. -/
theorem excellent_mass_error_le {C : ℝ} (P : Condition39 C) :
    excellentCriticalIndexError P + Real.exp (-((P.k : ℝ)^((1 : ℝ)/4))) ≤
      Real.exp (-8*(P.ell₁ : ℝ)^2)/2 := by
  have hpoolBudget : ((3*P.k+1 : ℕ) : ℝ) *
      (⌈Real.exp (10*(P.k : ℝ)^4)⌉₊ : ℝ) * (2 : ℝ)^(18*P.k^2*P.ell₁) /
      (P.t : ℝ) ≤ Real.exp (-8*(P.ell₁ : ℝ)^2)/4 := by
    have hsk : P.s ≤ P.k := (Nat.le_mul_of_pos_left P.s (Nat.two_pow_pos _)).trans
      (two_pow_mul_s_le_k P)
    have hells : P.ell₁ ≤ P.s := by rw [P.s_eq]; omega
    have hellk : P.ell₁ ≤ P.k := hells.trans hsk
    have hCq := C_mul_q₀_le_ell₁ P
    have hqR : (1 : ℝ) ≤ (P.q₀ : ℝ) := by exact_mod_cast P.q₀_pos
    have h40R : (40 : ℝ) ≤ (P.ell₁ : ℝ) := by nlinarith only [hCq,P.hC,hqR]
    have hell40 : 40 ≤ P.ell₁ := by exact_mod_cast h40R
    have hk10 : 10 ≤ P.k := by omega
    have ht40 : Real.exp (40*(P.k : ℝ)^4) ≤ (P.t : ℝ) :=
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right P.hC (by positivity))).trans P.t_ge
    exact critical_pool_density_budget hk10 hellk ht40
  have hnoShort : Real.exp (-((P.k : ℝ)^((1 : ℝ)/4))) ≤
      Real.exp (-8*(P.ell₁ : ℝ)^2)/4 := by
    have hℓ : (1 : ℝ) ≤ (P.ell₁ : ℝ) := by exact_mod_cast P.ell₁_pos
    have h40 : 40*(P.ell₁ : ℝ)^2 ≤ (P.ell₂ : ℝ) := by
      nlinarith [P.ell₂_ge,P.hC,P.ell₁_le_q₂,sq_nonneg ((P.q₂ : ℝ)-(P.ell₁ : ℝ))]
    have hk : Real.exp (Real.exp (P.ell₂ : ℝ)) ≤ (P.k : ℝ) := by
      have hone : (1 : ℝ) ≤ P.ε ^ (-C) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos P.ε_pos P.ε_lt_one.le
          (by linarith [P.C_pos])
      nlinarith [P.k_ge,Real.exp_pos (Real.exp (P.ell₂ : ℝ))]
    have hroot : Real.exp (Real.exp (P.ell₂ : ℝ)*((1 : ℝ)/4)) ≤
        (P.k : ℝ)^((1 : ℝ)/4) := by
      rw [Real.exp_mul]
      exact Real.rpow_le_rpow (by positivity) hk (by norm_num)
    have hrootlow : 8*(P.ell₁ : ℝ)^2+3 ≤ (P.k : ℝ)^((1 : ℝ)/4) := by
      nlinarith only [hℓ,h40,hroot,Real.add_one_le_exp (P.ell₂ : ℝ),
        Real.add_one_le_exp (Real.exp (P.ell₂ : ℝ)*((1 : ℝ)/4))]
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
    calc _ ≤ Real.exp (-(8*(P.ell₁ : ℝ)^2+3))*4 :=
           mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hrootlow]))
             (by norm_num)
         _ ≤ Real.exp (-(8*(P.ell₁ : ℝ)^2+3))*Real.exp 3 :=
           mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 3] : (4 : ℝ) ≤ Real.exp 3)
             (Real.exp_pos _).le
         _ = _ := by rw [← Real.exp_add]; congr 1; ring
  unfold excellentCriticalIndexError
  linarith

/-- **Claim 6.57 of TR26-179**: if good tuples have probability at least `exp(-8ℓ₁²)` (the
conclusion of Claim 6.56), then excellent tuples have probability at least `exp(-30ℓ₁²)`. By
`prob_good_not_excellent_le` and `excellent_mass_error_le`, good-but-not-excellent tuples have
probability at most `exp(-8ℓ₁²)/2`. -/
theorem prob_isExcellent3_ge {C : ℝ} (P : Condition39 C) {H : Hypergraph3 V} [NeZero P.t]
    [Nonempty (EdgeChoice H P.k)] (hq₀ : P.q₀ ≤ 2 * P.ell₁)
    (F : AliceTable3 H P.k P.t) (G : BobTable3 V P.k P.t) (𝒢 : BobChoice V P.k P.t)
    (μ : FDist (DinSample H P.k P.t))
    (hμ : μ = dInPlus H P.k P.ell₁ P.ell₂ P.t P.s P.q₀ hq₀ P.ell₁_pos (betaNN P) (betaNN_le_one P))
    (hgood : Real.exp (-8 * (P.ell₁ : ℝ) ^ 2)
      ≤ dinProb μ (fun z => ∃ c : Fin P.t,
          IsGood3 P.ell₁ P.s P.q₀ c F G 𝒢 (alicePacket3 z.1) (bobPacket3 z.2.2) z.2.1)) :
    Real.exp (-30 * (P.ell₁ : ℝ) ^ 2)
      ≤ dinProb μ (fun z =>
          IsExcellent3 P.ell₁ P.q₀ P.τ F 𝒢 (alicePacket3 z.1) (bobPacket3 z.2.2) z.2.1) := by
  classical
  have herror := excellent_mass_error_le P
  let Good (z : DinSample H P.k P.t) := ∃ c : Fin P.t,
    IsGood3 P.ell₁ P.s P.q₀ c F G 𝒢 (alicePacket3 z.1) (bobPacket3 z.2.2) z.2.1
  let Excellent (z : DinSample H P.k P.t) :=
    IsExcellent3 P.ell₁ P.q₀ P.τ F 𝒢 (alicePacket3 z.1) (bobPacket3 z.2.2) z.2.1
  have hbadBound := prob_good_not_excellent_le P hq₀ F G 𝒢 μ hμ
  have hbad : dinProb μ (fun z => Good z ∧ ¬Excellent z) ≤
      Real.exp (-8*(P.ell₁ : ℝ)^2)/2 := by
    exact hbadBound.trans herror
  have hsplitGood := ProbAux.prob_split_and μ Good Excellent
  have hgoodExcellent := dinProb_mono μ
    (E := fun z => Good z ∧ Excellent z) (F := Excellent) (fun _ h => h.2)
  have hexc : Real.exp (-8*(P.ell₁ : ℝ)^2)/2 ≤ dinProb μ Excellent := by
    change Real.exp (-8*(P.ell₁ : ℝ)^2) ≤ dinProb μ Good at hgood
    linarith only [hgood,hsplitGood,hgoodExcellent,hbad]
  refine le_trans ?_ hexc
  have hℓ : (1 : ℝ) ≤ (P.ell₁ : ℝ) := by exact_mod_cast P.ell₁_pos
  have htwo : (2 : ℝ) ≤ Real.exp (22*(P.ell₁ : ℝ)^2) := by
    nlinarith only [hℓ,Real.add_one_le_exp (22*(P.ell₁ : ℝ)^2)]
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  calc Real.exp (-30*(P.ell₁ : ℝ)^2)*2 ≤
        Real.exp (-30*(P.ell₁ : ℝ)^2)*Real.exp (22*(P.ell₁ : ℝ)^2) :=
          mul_le_mul_of_nonneg_left htwo (Real.exp_pos _).le
       _ = _ := by rw [← Real.exp_add]; congr 1; ring

end Hardness.FourToOne.Inner
