import UniqueGames.ConstantRegime.CompressedQary.LocalView.EndpointRoute

/-!
# UniqueGames.ConstantRegime.CompressedQary.LocalView.ContextSoundness

Context-wise soundness for local-view payload bundles.

Instead of extracting a bounded list of global explanations, a Johnson-style sampler can round
each accepted edge by its nonpayload context.  If accepted compressed edges are payload-satisfied
by the corresponding context-rounded labeling, and if payload sampling is dominated
context-by-context by the base game, then compressed soundness follows directly from base
soundness.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace LocalViewPayloadBundleData

variable {V Label E Context : Type}
variable [Fintype V] [Fintype Label] [Fintype E] [DecidableEq Label]
variable [Fintype Context] [DecidableEq Context]
variable {H : Games.Unique.UG V Label E} {K : ℕ}

instance instFintypeView
    (D : LocalViewPayloadBundleData H K) :
    Fintype D.View :=
  D.fintypeView

instance instFintypeEdgeC
    (D : LocalViewPayloadBundleData H K) :
    Fintype D.EdgeC :=
  D.fintypeEdgeC

/-- Mass of compressed edges with a specified context. -/
def contextMass
    (D : LocalViewPayloadBundleData H K)
    (ctx : D.EdgeC → Context) (C : Context) : ℝ :=
  D.compressedEdgeMass (fun c => ctx c = C)

/-- Context-weighted average of base-game values of context-rounded labelings. -/
def contextBaseValueAvg
    (D : LocalViewPayloadBundleData H K)
    (ctx : D.EdgeC → Context)
    (round : (D.View → TableLabel Label K) → Context → V → Label)
    (ℓ : D.View → TableLabel Label K) : ℝ :=
  ∑ C : Context, D.contextMass ctx C * H.val (round ℓ C)

/--
Pointwise context rounding soundness: every accepted compressed edge has its payload edge
satisfied by the labeling rounded from that edge's context.
-/
def ContextRoundingPayloadSound
    (D : LocalViewPayloadBundleData H K)
    (ctx : D.EdgeC → Context)
    (round : (D.View → TableLabel Label K) → Context → V → Label) : Prop :=
  ∀ ℓ : D.View → TableLabel Label K,
    ∀ c : D.EdgeC,
      D.compressedUG.sat ℓ c →
        H.sat (round ℓ (ctx c)) (D.payloadEdge c)

/--
Contextual payload domination: within each context fiber, the payload-edge acceptance mass of
any context-rounded global labeling is bounded by the context mass times its base-game value,
up to an additive `σ`.
-/
def ContextualPayloadDomination
    (D : LocalViewPayloadBundleData H K)
    (ctx : D.EdgeC → Context)
    (round : (D.View → TableLabel Label K) → Context → V → Label)
    (σ : ℝ) : Prop :=
  ∀ ℓ : D.View → TableLabel Label K,
    ∀ C : Context,
      D.compressedEdgeMass
          (fun c => ctx c = C ∧ H.sat (round ℓ C) (D.payloadEdge c))
        ≤
      D.contextMass ctx C * (H.val (round ℓ C) + σ)

@[simp]
lemma compressedEdgeMass_true
    (D : LocalViewPayloadBundleData H K) :
    D.compressedEdgeMass (fun _ => True) = 1 := by
  let : Fintype D.EdgeC := D.fintypeEdgeC
  have hne : (D.compressedUG.tot : ℝ) ≠ 0 := ne_of_gt D.compressedUG_tot_pos
  have hne_sum : (∑ c : D.EdgeC, (D.compressedUG.w c : ℝ)) ≠ 0 := by
    simpa [Games.Unique.UG.tot] using hne
  simp [compressedEdgeMass, ugEdgeWeightedAvg, Games.Unique.UG.tot, hne_sum]

lemma compressedEdgeMass_nonneg
    (D : LocalViewPayloadBundleData H K) (U : D.EdgeC → Prop) :
    0 ≤ D.compressedEdgeMass U := by
  let : Fintype D.EdgeC := D.fintypeEdgeC
  unfold compressedEdgeMass ugEdgeWeightedAvg
  exact div_nonneg
    (Finset.sum_nonneg fun c _ =>
      mul_nonneg (NNReal.coe_nonneg (D.compressedUG.w c)) (by
        by_cases hU : U c <;> simp [hU]))
    (le_of_lt D.compressedUG_tot_pos)

omit [DecidableEq Context] in
lemma sum_contextMass_eq_one
    (D : LocalViewPayloadBundleData H K)
    (ctx : D.EdgeC → Context) :
    (∑ C : Context, D.contextMass ctx C) = 1 := by
  let : Fintype D.EdgeC := D.fintypeEdgeC
  let ind : Context → D.EdgeC → ℝ := fun C c =>
    @ite ℝ (ctx c = C) (Classical.propDecidable (ctx c = C)) 1 0
  unfold contextMass compressedEdgeMass ugEdgeWeightedAvg
  change
    (∑ C : Context,
      (∑ c : D.EdgeC, (D.compressedUG.w c : ℝ) * ind C c) /
        (D.compressedUG.tot : ℝ)) = 1
  rw [← Finset.sum_div]
  rw [Finset.sum_comm]
  have hnum :
      (∑ y : D.EdgeC,
        ∑ x : Context, (D.compressedUG.w y : ℝ) * ind x y)
        =
      ∑ y : D.EdgeC, (D.compressedUG.w y : ℝ) := by
    refine Finset.sum_congr rfl ?_
    intro c _
    rw [← Finset.mul_sum]
    have hsum : (∑ C : Context, ind C c) = 1 := by
      unfold ind
      rw [Finset.sum_eq_single (ctx c)]
      · simp
      · intro b _ hb
        have hne : ctx c ≠ b := fun h => hb h.symm
        simp [hne]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ (ctx c)))
    rw [hsum, mul_one]
  have hne : (∑ c : D.EdgeC, (D.compressedUG.w c : ℝ)) ≠ 0 := by
    simpa [Games.Unique.UG.tot] using (ne_of_gt D.compressedUG_tot_pos)
  rw [hnum]
  simp [Games.Unique.UG.tot, hne]

lemma value_le_sum_context_payloadMass
    (D : LocalViewPayloadBundleData H K)
    (ctx : D.EdgeC → Context)
    (round : (D.View → TableLabel Label K) → Context → V → Label)
    (hsound : D.ContextRoundingPayloadSound ctx round)
    (ℓ : D.View → TableLabel Label K) :
    D.compressedUG.val ℓ ≤
      ∑ C : Context,
        D.compressedEdgeMass
          (fun c => ctx c = C ∧ H.sat (round ℓ C) (D.payloadEdge c)) := by
  let : Fintype D.EdgeC := D.fintypeEdgeC
  have hpoint :
      ∀ c : D.EdgeC,
        ugEdgeSatIndicator D.compressedUG ℓ c ≤
          ∑ C : Context,
            (if ctx c = C ∧ H.sat (round ℓ C) (D.payloadEdge c) then 1 else 0 : ℝ) := by
    intro c
    by_cases hsat : D.compressedUG.sat ℓ c
    · have hpayload : H.sat (round ℓ (ctx c)) (D.payloadEdge c) :=
        hsound ℓ c hsat
      have hterm :
          (if ctx c = ctx c ∧ H.sat (round ℓ (ctx c)) (D.payloadEdge c)
            then 1 else 0 : ℝ) = 1 := by
        simp [hpayload]
      have hsum_nonneg :
          ∀ C ∈ (Finset.univ : Finset Context),
            0 ≤
              (if ctx c = C ∧ H.sat (round ℓ C) (D.payloadEdge c) then 1 else 0 : ℝ) := by
        intro C _
        split <;> norm_num
      calc
        ugEdgeSatIndicator D.compressedUG ℓ c = 1 := by
          simp [ugEdgeSatIndicator, hsat]
        _ =
          (if ctx c = ctx c ∧ H.sat (round ℓ (ctx c)) (D.payloadEdge c)
            then 1 else 0 : ℝ) := hterm.symm
        _ ≤
          ∑ C : Context,
            (if ctx c = C ∧ H.sat (round ℓ C) (D.payloadEdge c) then 1 else 0 : ℝ) :=
          Finset.single_le_sum hsum_nonneg (Finset.mem_univ (ctx c))
    · have hsum_nonneg :
          0 ≤
            ∑ C : Context,
              (if ctx c = C ∧ H.sat (round ℓ C) (D.payloadEdge c)
                then 1 else 0 : ℝ) := by
        refine Finset.sum_nonneg ?_
        intro C _
        split <;> norm_num
      simp [ugEdgeSatIndicator, hsat]
  have havg :
      ugEdgeWeightedAvg D.compressedUG (ugEdgeSatIndicator D.compressedUG ℓ) ≤
        ugEdgeWeightedAvg D.compressedUG
          (fun c =>
            ∑ C : Context,
              (if ctx c = C ∧ H.sat (round ℓ C) (D.payloadEdge c)
                then 1 else 0 : ℝ)) := by
    exact ugEdgeWeightedAvg_mono D.compressedUG D.compressedUG_tot_pos hpoint
  have hlinear :
      ugEdgeWeightedAvg D.compressedUG
          (fun c =>
            ∑ C : Context,
              (if ctx c = C ∧ H.sat (round ℓ C) (D.payloadEdge c)
                then 1 else 0 : ℝ))
        =
      ∑ C : Context,
        D.compressedEdgeMass
          (fun c => ctx c = C ∧ H.sat (round ℓ C) (D.payloadEdge c)) := by
    unfold compressedEdgeMass ugEdgeWeightedAvg
    rw [← Finset.sum_div]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro c _
    rw [Finset.mul_sum]
    simp
  have hval :
      D.compressedUG.val ℓ =
        ugEdgeWeightedAvg D.compressedUG (ugEdgeSatIndicator D.compressedUG ℓ) := by
    exact (ugEdgeWeightedAvg_satIndicator_eq_val D.compressedUG ℓ D.compressedUG_tot_pos).symm
  rw [hval]
  exact le_trans havg (le_of_eq hlinear)

/--
Compressed value is controlled by the context-weighted average of base values plus `σ`.
-/
theorem compressedUG_value_le_contextBaseValueAvg_add_sigma
    (D : LocalViewPayloadBundleData H K)
    (ctx : D.EdgeC → Context)
    (round : (D.View → TableLabel Label K) → Context → V → Label)
    {σ : ℝ}
    (hsound : D.ContextRoundingPayloadSound ctx round)
    (hdom : D.ContextualPayloadDomination ctx round σ)
    (ℓ : D.View → TableLabel Label K) :
    D.compressedUG.val ℓ ≤ D.contextBaseValueAvg ctx round ℓ + σ := by
  have hpayload :=
    D.value_le_sum_context_payloadMass ctx round hsound ℓ
  have hdom_sum :
      ∑ C : Context,
        D.compressedEdgeMass
          (fun c => ctx c = C ∧ H.sat (round ℓ C) (D.payloadEdge c))
      ≤
      ∑ C : Context, D.contextMass ctx C * (H.val (round ℓ C) + σ) := by
    refine Finset.sum_le_sum ?_
    intro C _
    exact hdom ℓ C
  have hsplit :
      (∑ C : Context, D.contextMass ctx C * (H.val (round ℓ C) + σ)) =
        D.contextBaseValueAvg ctx round ℓ + σ * (∑ C : Context, D.contextMass ctx C) := by
    unfold contextBaseValueAvg
    calc
      (∑ C : Context, D.contextMass ctx C * (H.val (round ℓ C) + σ))
          =
        ∑ C : Context,
          (D.contextMass ctx C * H.val (round ℓ C) + D.contextMass ctx C * σ) := by
            refine Finset.sum_congr rfl ?_
            intro C _
            ring
      _ =
        (∑ C : Context, D.contextMass ctx C * H.val (round ℓ C)) +
          ∑ C : Context, D.contextMass ctx C * σ := by
            rw [Finset.sum_add_distrib]
      _ =
        (∑ C : Context, D.contextMass ctx C * H.val (round ℓ C)) +
          σ * (∑ C : Context, D.contextMass ctx C) := by
            rw [← Finset.sum_mul]
            ring
  have hmass := D.sum_contextMass_eq_one ctx
  calc
    D.compressedUG.val ℓ
        ≤
      ∑ C : Context,
        D.compressedEdgeMass
          (fun c => ctx c = C ∧ H.sat (round ℓ C) (D.payloadEdge c)) := hpayload
    _ ≤ ∑ C : Context, D.contextMass ctx C * (H.val (round ℓ C) + σ) := hdom_sum
    _ = D.contextBaseValueAvg ctx round ℓ + σ := by
      rw [hsplit, hmass]
      ring

/--
Direct context-wise compressed soundness from base-game soundness.
-/
theorem compressedUG_soundness_of_contextualPayloadDomination
    (D : LocalViewPayloadBundleData H K)
    (ctx : D.EdgeC → Context)
    (round : (D.View → TableLabel Label K) → Context → V → Label)
    {σ δ₀ : ℝ}
    (hsound : D.ContextRoundingPayloadSound ctx round)
    (hdom : D.ContextualPayloadDomination ctx round σ)
    (hbase : ∀ F : V → Label, H.val F ≤ δ₀)
    (ℓ : D.View → TableLabel Label K) :
    D.compressedUG.val ℓ ≤ δ₀ + σ := by
  have hval :=
    D.compressedUG_value_le_contextBaseValueAvg_add_sigma ctx round hsound hdom ℓ
  have hbase_avg :
      D.contextBaseValueAvg ctx round ℓ ≤ δ₀ * (∑ C : Context, D.contextMass ctx C) := by
    unfold contextBaseValueAvg
    calc
      (∑ C : Context, D.contextMass ctx C * H.val (round ℓ C))
          ≤ ∑ C : Context, D.contextMass ctx C * δ₀ := by
            refine Finset.sum_le_sum ?_
            intro C _
            exact mul_le_mul_of_nonneg_left (hbase (round ℓ C))
              (D.compressedEdgeMass_nonneg _)
      _ = δ₀ * (∑ C : Context, D.contextMass ctx C) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro C _
            ring
  have hmass := D.sum_contextMass_eq_one ctx
  have hbase_avg' : D.contextBaseValueAvg ctx round ℓ ≤ δ₀ := by
    rw [hmass] at hbase_avg
    simpa using hbase_avg
  linarith

end LocalViewPayloadBundleData

end

end UniqueGames.ConstantRegime
