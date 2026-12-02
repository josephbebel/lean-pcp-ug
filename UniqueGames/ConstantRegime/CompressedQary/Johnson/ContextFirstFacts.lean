import UniqueGames.ConstantRegime.CompressedQary.Johnson.EndpointAtom
import UniqueGames.ConstantRegime.CompressedQary.Johnson.PayloadSamplerFacts

/-!
# UniqueGames.ConstantRegime.CompressedQary.Johnson.ContextFirstFacts

Sampler facts for the Johnson context-first weights.

The context-first sampler chooses a nonpayload context uniformly and then samples a base edge
conditioned on being fresh for that context.  This file proves the exact fixed-context mass
identities needed for the contextual marginal domination theorem.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

open scoped BigOperators

namespace JohnsonPayloadSampler

variable {X Label E : Type}
variable {H : Games.Unique.UG X Label E} {K : ℕ}
variable [Fintype X] [Fintype Label] [Fintype E] [DecidableEq Label]
variable [Fintype (JohnsonPayloadContext X K)]

omit [Fintype Label] [DecidableEq Label] in
theorem baseEdgeSetMass_withZeroIdentityLoops_eq
    (U : Sum E X → Prop) :
    LocalViewPayloadBundleData.baseEdgeSetMass H.withZeroIdentityLoops U =
      LocalViewPayloadBundleData.baseEdgeSetMass H (fun e => U (Sum.inl e)) := by
  classical
  unfold LocalViewPayloadBundleData.baseEdgeSetMass ugEdgeWeightedAvg
  simp [Games.Unique.UG.tot]

omit [Fintype X] [Fintype Label] [DecidableEq Label] in
theorem baseEdgeSetMass_nonneg
    (H : Games.Unique.UG X Label E)
    (U : E → Prop)
    (hHpos : 0 < (H.tot : ℝ)) :
    0 ≤ LocalViewPayloadBundleData.baseEdgeSetMass H U := by
  classical
  unfold LocalViewPayloadBundleData.baseEdgeSetMass ugEdgeWeightedAvg
  refine div_nonneg ?_ (le_of_lt hHpos)
  refine Finset.sum_nonneg ?_
  intro e _
  exact mul_nonneg (NNReal.coe_nonneg (H.w e)) (by
    by_cases hU : U e <;> simp [hU])

omit [Fintype X] [Fintype Label] [DecidableEq Label] in
theorem baseEdgeSetMass_le_one
    (H : Games.Unique.UG X Label E)
    (U : E → Prop)
    (hHpos : 0 < (H.tot : ℝ)) :
    LocalViewPayloadBundleData.baseEdgeSetMass H U ≤ 1 := by
  classical
  calc
    LocalViewPayloadBundleData.baseEdgeSetMass H U
        ≤ ugEdgeWeightedAvg H (fun _e : E => 1) := by
          unfold LocalViewPayloadBundleData.baseEdgeSetMass
          refine ugEdgeWeightedAvg_mono H hHpos ?_
          intro e
          by_cases hU : U e <;> simp [hU]
    _ = 1 := by
          unfold ugEdgeWeightedAvg
          have hden_ne : (H.tot : ℝ) ≠ 0 := ne_of_gt hHpos
          have hsum : (∑ e : E, (H.w e : ℝ) * 1) = (H.tot : ℝ) := by
            simp [Games.Unique.UG.tot]
          rw [hsum]
          field_simp [hden_ne]

omit [Fintype X] [Fintype Label] [DecidableEq Label]
  [Fintype (JohnsonPayloadContext X K)] in
theorem freshTot_add_badWeight_eq_tot
    (H : Games.Unique.UG X Label E)
    (C : JohnsonPayloadContext X K) :
    (JohnsonPayloadContext.freshTot H C : ℝ) +
      (∑ e : E,
        (H.w e : ℝ) *
          (if JohnsonPayloadContext.badEdge H C e then 1 else 0 : ℝ)) =
      (H.tot : ℝ) := by
  classical
  rw [JohnsonPayloadContext.freshTot, Games.Unique.UG.tot, NNReal.coe_sum]
  rw [NNReal.coe_sum]
  change
    (∑ e : E,
        (((if JohnsonPayloadContext.freshEdge H C e then H.w e else 0) : NNReal) : ℝ)) +
      (∑ e : E,
        (H.w e : ℝ) *
          (if JohnsonPayloadContext.badEdge H C e then 1 else 0 : ℝ)) =
      ∑ e : E, (H.w e : ℝ)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro e _
  by_cases hfresh : JohnsonPayloadContext.freshEdge H C e
  · simp [hfresh, JohnsonPayloadContext.badEdge]
  · simp [hfresh, JohnsonPayloadContext.badEdge]

omit [Fintype X] [Fintype Label] [DecidableEq Label]
  [Fintype (JohnsonPayloadContext X K)] in
theorem freshPayloadWeight_le_totalPayloadWeight
    (H : Games.Unique.UG X Label E)
    (C : JohnsonPayloadContext X K)
    (U : E → Prop) :
    (∑ e : {e : E // JohnsonPayloadContext.freshEdge H C e},
        (H.w e.1 : ℝ) * (if U e.1 then 1 else 0 : ℝ)) ≤
      ∑ e : E, (H.w e : ℝ) * (if U e then 1 else 0 : ℝ) := by
  classical
  have hfreshU_eq :
      (∑ e : {e : E // JohnsonPayloadContext.freshEdge H C e},
          (H.w e.1 : ℝ) * (if U e.1 then 1 else 0 : ℝ)) =
        ∑ e : E,
          if JohnsonPayloadContext.freshEdge H C e then
            (H.w e : ℝ) * (if U e then 1 else 0 : ℝ)
          else 0 := by
    rw [← Finset.sum_filter]
    rw [← Finset.sum_subtype_eq_sum_filter (s := Finset.univ)
      (f := fun e : E => (H.w e : ℝ) * (if U e then 1 else 0 : ℝ))
      (p := JohnsonPayloadContext.freshEdge H C)]
    simp
  rw [hfreshU_eq]
  refine Finset.sum_le_sum ?_
  intro e _
  by_cases hfresh : JohnsonPayloadContext.freshEdge H C e
  · simp [hfresh]
  · have hnonneg : 0 ≤ (H.w e : ℝ) * (if U e then 1 else 0 : ℝ) := by
      by_cases hU : U e <;> simp [hU]
    simpa [hfresh] using hnonneg

omit [Fintype X] [Fintype Label] [DecidableEq Label]
  [Fintype (JohnsonPayloadContext X K)] in
theorem totalPayloadWeight_le_freshPayloadWeight_add_badWeight
    (H : Games.Unique.UG X Label E)
    (C : JohnsonPayloadContext X K)
    (U : E → Prop) :
    (∑ e : E, (H.w e : ℝ) * (if U e then 1 else 0 : ℝ)) ≤
      (∑ e : {e : E // JohnsonPayloadContext.freshEdge H C e},
          (H.w e.1 : ℝ) * (if U e.1 then 1 else 0 : ℝ)) +
        ∑ e : E,
          (H.w e : ℝ) *
            (if JohnsonPayloadContext.badEdge H C e then 1 else 0 : ℝ) := by
  classical
  have hfreshU_eq :
      (∑ e : {e : E // JohnsonPayloadContext.freshEdge H C e},
          (H.w e.1 : ℝ) * (if U e.1 then 1 else 0 : ℝ)) =
        ∑ e : E,
          if JohnsonPayloadContext.freshEdge H C e then
            (H.w e : ℝ) * (if U e then 1 else 0 : ℝ)
          else 0 := by
    rw [← Finset.sum_filter]
    rw [← Finset.sum_subtype_eq_sum_filter (s := Finset.univ)
      (f := fun e : E => (H.w e : ℝ) * (if U e then 1 else 0 : ℝ))
      (p := JohnsonPayloadContext.freshEdge H C)]
    simp
  rw [hfreshU_eq]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum ?_
  intro e _
  by_cases hfresh : JohnsonPayloadContext.freshEdge H C e
  · simp [hfresh, JohnsonPayloadContext.badEdge]
  · by_cases hU : U e
    · simp [hfresh, hU, JohnsonPayloadContext.badEdge]
    · have hbad : JohnsonPayloadContext.badEdge H C e := hfresh
      simp [hfresh, hU, hbad]

omit [Fintype Label] [DecidableEq Label] in
theorem contextFirstWeight_context_rawMass_eq_inv_card
    (C : JohnsonPayloadContext X K)
    (hCtxPos : 0 < (Fintype.card (JohnsonPayloadContext X K) : ℝ))
    (hFreshC : 0 < (JohnsonPayloadContext.freshTot H C : ℝ)) :
    (∑ c : JohnsonPayloadEdge H K,
        (contextFirstWeight H K c : ℝ) *
          (if context c = C then 1 else 0 : ℝ)) =
      1 / (Fintype.card (JohnsonPayloadContext X K) : ℝ) := by
  classical
  let e :
      JohnsonPayloadEdge H K ≃
        Σ C : JohnsonPayloadContext X K,
          {e : E // JohnsonPayloadContext.freshEdge H C e} :=
    JohnsonPayloadEdge.equivContextFreshEdge
  have hsum_equiv :
      (∑ c : JohnsonPayloadEdge H K,
          (contextFirstWeight H K c : ℝ) *
            (if context c = C then 1 else 0 : ℝ)) =
        ∑ p : Σ C' : JohnsonPayloadContext X K,
            {e : E // JohnsonPayloadContext.freshEdge H C' e},
          ((H.w p.2.1 : ℝ) /
            ((Fintype.card (JohnsonPayloadContext X K) : ℝ) *
              (JohnsonPayloadContext.freshTot H p.1 : ℝ))) *
            (if p.1 = C then 1 else 0 : ℝ) := by
    symm
    refine Fintype.sum_equiv e.symm
      (fun p =>
        ((H.w p.2.1 : ℝ) /
          ((Fintype.card (JohnsonPayloadContext X K) : ℝ) *
            (JohnsonPayloadContext.freshTot H p.1 : ℝ))) *
          (if p.1 = C then 1 else 0 : ℝ))
      (fun c =>
        (contextFirstWeight H K c : ℝ) *
          (if context c = C then 1 else 0 : ℝ)) ?_
    intro p
    cases p with
    | mk C' eFresh =>
        cases eFresh with
        | mk e' hfresh =>
            simp [context, e, JohnsonPayloadEdge.equivContextFreshEdge,
              JohnsonPayloadEdge.equivContextFreshEdgeSubtype,
              JohnsonPayloadEdge.contextFreshSubtypeEquivSigma, contextFirstWeight]
  rw [hsum_equiv]
  rw [Fintype.sum_sigma]
  rw [Finset.sum_eq_single C]
  · simp
    simpa [one_div] using
      contextFirstWeight_contextFreshEdge_sum_eq_inv_card H K C hCtxPos hFreshC
  · intro C' _ hC'
    simp [hC']
  · intro hCnot
    exact False.elim (hCnot (Finset.mem_univ C))

theorem contextFirstWeight_contextMass_eq_inv_card
    (πEquiv : E → Equiv.Perm Label)
    (hπ : ∀ e x, πEquiv e x = H.π e x)
    (C : JohnsonPayloadContext X K)
    (hCtxPos : 0 < (Fintype.card (JohnsonPayloadContext X K) : ℝ))
    (hFresh :
      ∀ C : JohnsonPayloadContext X K,
        0 < (JohnsonPayloadContext.freshTot H C : ℝ)) :
    (data πEquiv hπ (contextFirstWeight H K)
        (contextFirstWeight_total_pos H K hCtxPos hFresh)).contextMass context C =
      1 / (Fintype.card (JohnsonPayloadContext X K) : ℝ) := by
  classical
  have hnum :
      (∑ c : JohnsonPayloadEdge H K,
          (contextFirstWeight H K c : ℝ) *
            (if context c = C then 1 else 0 : ℝ)) =
        1 / (Fintype.card (JohnsonPayloadContext X K) : ℝ) :=
    contextFirstWeight_context_rawMass_eq_inv_card C hCtxPos (hFresh C)
  have hden :
      (∑ c : JohnsonPayloadEdge H K, (contextFirstWeight H K c : ℝ)) = 1 := by
    simpa using contextFirstWeight_total_eq_one (H := H) (K := K) hCtxPos hFresh
  unfold LocalViewPayloadBundleData.contextMass
  unfold LocalViewPayloadBundleData.compressedEdgeMass ugEdgeWeightedAvg
  simp [LocalViewPayloadBundleData.compressedUG, data, Games.Unique.UG.tot]
  have hnum' :
      (∑ x : JohnsonPayloadEdge H K,
          if context x = C then (contextFirstWeight H K x : ℝ) else 0) =
        ((Fintype.card (JohnsonPayloadContext X K) : ℝ)⁻¹) := by
    simpa [one_div, mul_comm] using hnum
  calc
    (∑ x : JohnsonPayloadEdge H K,
        if context x = C then (contextFirstWeight H K x : ℝ) else 0) /
        (∑ i : JohnsonPayloadEdge H K, (contextFirstWeight H K i : ℝ))
        =
      ((Fintype.card (JohnsonPayloadContext X K) : ℝ)⁻¹) /
        (∑ i : JohnsonPayloadEdge H K, (contextFirstWeight H K i : ℝ)) := by
          exact congrArg
            (fun t => t / (∑ i : JohnsonPayloadEdge H K, (contextFirstWeight H K i : ℝ)))
            hnum'
    _ = (Fintype.card (JohnsonPayloadContext X K) : ℝ)⁻¹ := by
          rw [hden]
          simp

omit [Fintype Label] [DecidableEq Label] in
theorem contextFirstWeight_context_payloadRawMass_eq
    (C : JohnsonPayloadContext X K)
    (U : E → Prop) :
    (∑ c : JohnsonPayloadEdge H K,
        (contextFirstWeight H K c : ℝ) *
          (if context c = C ∧ U c.e then 1 else 0 : ℝ)) =
      (∑ e : {e : E // JohnsonPayloadContext.freshEdge H C e},
          (H.w e.1 : ℝ) * (if U e.1 then 1 else 0 : ℝ)) /
        ((Fintype.card (JohnsonPayloadContext X K) : ℝ) *
          (JohnsonPayloadContext.freshTot H C : ℝ)) := by
  classical
  let e :
      JohnsonPayloadEdge H K ≃
        Σ C : JohnsonPayloadContext X K,
          {e : E // JohnsonPayloadContext.freshEdge H C e} :=
    JohnsonPayloadEdge.equivContextFreshEdge
  have hsum_equiv :
      (∑ c : JohnsonPayloadEdge H K,
          (contextFirstWeight H K c : ℝ) *
            (if context c = C ∧ U c.e then 1 else 0 : ℝ)) =
        ∑ p : Σ C' : JohnsonPayloadContext X K,
            {e : E // JohnsonPayloadContext.freshEdge H C' e},
          ((H.w p.2.1 : ℝ) /
            ((Fintype.card (JohnsonPayloadContext X K) : ℝ) *
              (JohnsonPayloadContext.freshTot H p.1 : ℝ))) *
            (if p.1 = C ∧ U p.2.1 then 1 else 0 : ℝ) := by
    symm
    refine Fintype.sum_equiv e.symm
      (fun p =>
        ((H.w p.2.1 : ℝ) /
          ((Fintype.card (JohnsonPayloadContext X K) : ℝ) *
            (JohnsonPayloadContext.freshTot H p.1 : ℝ))) *
          (if p.1 = C ∧ U p.2.1 then 1 else 0 : ℝ))
      (fun c =>
        (contextFirstWeight H K c : ℝ) *
          (if context c = C ∧ U c.e then 1 else 0 : ℝ)) ?_
    intro p
    cases p with
    | mk C' eFresh =>
        cases eFresh with
        | mk e' hfresh =>
            simp [context, e, JohnsonPayloadEdge.equivContextFreshEdge,
              JohnsonPayloadEdge.equivContextFreshEdgeSubtype,
              JohnsonPayloadEdge.contextFreshSubtypeEquivSigma, contextFirstWeight]
  rw [hsum_equiv]
  rw [Fintype.sum_sigma]
  rw [Finset.sum_eq_single C]
  · let denom : ℝ :=
      (Fintype.card (JohnsonPayloadContext X K) : ℝ) *
        (JohnsonPayloadContext.freshTot H C : ℝ)
    calc
      (∑ y : {e : E // JohnsonPayloadContext.freshEdge H C e},
          (H.w y.1 : ℝ) /
              ((Fintype.card (JohnsonPayloadContext X K) : ℝ) *
                (JohnsonPayloadContext.freshTot H C : ℝ)) *
            (if C = C ∧ U y.1 then 1 else 0 : ℝ))
          =
        ∑ y : {e : E // JohnsonPayloadContext.freshEdge H C e},
          ((H.w y.1 : ℝ) * (if U y.1 then 1 else 0 : ℝ)) / denom := by
            refine Finset.sum_congr rfl ?_
            intro y _
            by_cases hU : U y.1 <;> simp [denom, hU]
      _ =
        (∑ e : {e : E // JohnsonPayloadContext.freshEdge H C e},
            (H.w e.1 : ℝ) * (if U e.1 then 1 else 0 : ℝ)) / denom := by
            rw [← Finset.sum_div]
  · intro C' _ hC'
    simp [hC']
  · intro hCnot
    exact False.elim (hCnot (Finset.mem_univ C))

theorem contextFirstWeight_context_payloadSetMass_eq
    (πEquiv : E → Equiv.Perm Label)
    (hπ : ∀ e x, πEquiv e x = H.π e x)
    (C : JohnsonPayloadContext X K)
    (U : Sum E X → Prop)
    (hCtxPos : 0 < (Fintype.card (JohnsonPayloadContext X K) : ℝ))
    (hFresh :
      ∀ C : JohnsonPayloadContext X K,
        0 < (JohnsonPayloadContext.freshTot H C : ℝ)) :
    (data πEquiv hπ (contextFirstWeight H K)
        (contextFirstWeight_total_pos H K hCtxPos hFresh)).compressedEdgeMass
          (fun c => context c = C ∧ U
            ((data πEquiv hπ (contextFirstWeight H K)
              (contextFirstWeight_total_pos H K hCtxPos hFresh)).payloadEdge c)) =
      (∑ e : {e : E // JohnsonPayloadContext.freshEdge H C e},
          (H.w e.1 : ℝ) * (if U (Sum.inl e.1) then 1 else 0 : ℝ)) /
        ((Fintype.card (JohnsonPayloadContext X K) : ℝ) *
          (JohnsonPayloadContext.freshTot H C : ℝ)) := by
  classical
  have hnum :
      (∑ c : JohnsonPayloadEdge H K,
          (contextFirstWeight H K c : ℝ) *
            (if context c = C ∧ U (Sum.inl c.e) then 1 else 0 : ℝ)) =
        (∑ e : {e : E // JohnsonPayloadContext.freshEdge H C e},
            (H.w e.1 : ℝ) * (if U (Sum.inl e.1) then 1 else 0 : ℝ)) /
          ((Fintype.card (JohnsonPayloadContext X K) : ℝ) *
            (JohnsonPayloadContext.freshTot H C : ℝ)) :=
    contextFirstWeight_context_payloadRawMass_eq C (fun e => U (Sum.inl e))
  have hden :
      (∑ c : JohnsonPayloadEdge H K, (contextFirstWeight H K c : ℝ)) = 1 := by
    simpa using contextFirstWeight_total_eq_one (H := H) (K := K) hCtxPos hFresh
  unfold LocalViewPayloadBundleData.compressedEdgeMass ugEdgeWeightedAvg
  simp [LocalViewPayloadBundleData.compressedUG, LocalViewPayloadBundleData.payloadEdge, data,
    Games.Unique.UG.tot, baseEdge]
  have hnum' :
      (∑ x : JohnsonPayloadEdge H K,
          if context x = C ∧ U (Sum.inl x.e) then (contextFirstWeight H K x : ℝ) else 0) =
        (∑ x : {e : E // JohnsonPayloadContext.freshEdge H C e},
            if U (Sum.inl x.1) then (H.w x.1 : ℝ) else 0) /
          ((Fintype.card (JohnsonPayloadContext X K) : ℝ) *
            (JohnsonPayloadContext.freshTot H C : ℝ)) := by
    simpa [mul_comm] using hnum
  calc
    (∑ x : JohnsonPayloadEdge H K,
        if context x = C ∧ U (Sum.inl x.e) then (contextFirstWeight H K x : ℝ) else 0) /
        (∑ i : JohnsonPayloadEdge H K, (contextFirstWeight H K i : ℝ))
        =
      ((∑ x : {e : E // JohnsonPayloadContext.freshEdge H C e},
          if U (Sum.inl x.1) then (H.w x.1 : ℝ) else 0) /
        ((Fintype.card (JohnsonPayloadContext X K) : ℝ) *
          (JohnsonPayloadContext.freshTot H C : ℝ))) /
        (∑ i : JohnsonPayloadEdge H K, (contextFirstWeight H K i : ℝ)) := by
          exact congrArg
            (fun t => t / (∑ i : JohnsonPayloadEdge H K, (contextFirstWeight H K i : ℝ)))
            hnum'
    _ =
      (∑ x : {e : E // JohnsonPayloadContext.freshEdge H C e},
          if U (Sum.inl x.1) then (H.w x.1 : ℝ) else 0) /
        ((Fintype.card (JohnsonPayloadContext X K) : ℝ) *
          (JohnsonPayloadContext.freshTot H C : ℝ)) := by
          rw [hden]
          simp

omit [Fintype Label] [DecidableEq Label] in
theorem contextFirstWeight_payloadRawMass_eq
    (U : E → Prop) :
    (∑ c : JohnsonPayloadEdge H K,
        (contextFirstWeight H K c : ℝ) *
          (if U c.e then 1 else 0 : ℝ)) =
      ∑ C : JohnsonPayloadContext X K,
        (∑ e : {e : E // JohnsonPayloadContext.freshEdge H C e},
            (H.w e.1 : ℝ) * (if U e.1 then 1 else 0 : ℝ)) /
          ((Fintype.card (JohnsonPayloadContext X K) : ℝ) *
            (JohnsonPayloadContext.freshTot H C : ℝ)) := by
  classical
  let e :
      JohnsonPayloadEdge H K ≃
        Σ C : JohnsonPayloadContext X K,
          {e : E // JohnsonPayloadContext.freshEdge H C e} :=
    JohnsonPayloadEdge.equivContextFreshEdge
  have hsum_equiv :
      (∑ c : JohnsonPayloadEdge H K,
          (contextFirstWeight H K c : ℝ) *
            (if U c.e then 1 else 0 : ℝ)) =
        ∑ p : Σ C : JohnsonPayloadContext X K,
            {e : E // JohnsonPayloadContext.freshEdge H C e},
          ((H.w p.2.1 : ℝ) /
            ((Fintype.card (JohnsonPayloadContext X K) : ℝ) *
              (JohnsonPayloadContext.freshTot H p.1 : ℝ))) *
            (if U p.2.1 then 1 else 0 : ℝ) := by
    symm
    refine Fintype.sum_equiv e.symm
      (fun p =>
        ((H.w p.2.1 : ℝ) /
          ((Fintype.card (JohnsonPayloadContext X K) : ℝ) *
            (JohnsonPayloadContext.freshTot H p.1 : ℝ))) *
          (if U p.2.1 then 1 else 0 : ℝ))
      (fun c =>
        (contextFirstWeight H K c : ℝ) *
          (if U c.e then 1 else 0 : ℝ)) ?_
    intro p
    cases p with
    | mk C eFresh =>
        cases eFresh with
        | mk e' hfresh =>
            simp [e, JohnsonPayloadEdge.equivContextFreshEdge,
              JohnsonPayloadEdge.equivContextFreshEdgeSubtype,
              JohnsonPayloadEdge.contextFreshSubtypeEquivSigma, contextFirstWeight]
  rw [hsum_equiv]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl ?_
  intro C _
  let denom : ℝ :=
    (Fintype.card (JohnsonPayloadContext X K) : ℝ) *
      (JohnsonPayloadContext.freshTot H C : ℝ)
  calc
    (∑ y : {e : E // JohnsonPayloadContext.freshEdge H C e},
        (H.w y.1 : ℝ) /
            ((Fintype.card (JohnsonPayloadContext X K) : ℝ) *
              (JohnsonPayloadContext.freshTot H C : ℝ)) *
          (if U y.1 then 1 else 0 : ℝ))
        =
      ∑ y : {e : E // JohnsonPayloadContext.freshEdge H C e},
        ((H.w y.1 : ℝ) * (if U y.1 then 1 else 0 : ℝ)) / denom := by
          refine Finset.sum_congr rfl ?_
          intro y _
          by_cases hU : U y.1 <;> simp [denom, hU]
    _ =
      (∑ e : {e : E // JohnsonPayloadContext.freshEdge H C e},
          (H.w e.1 : ℝ) * (if U e.1 then 1 else 0 : ℝ)) / denom := by
          rw [← Finset.sum_div]

theorem contextFirstWeight_payloadSetMass_eq
    (πEquiv : E → Equiv.Perm Label)
    (hπ : ∀ e x, πEquiv e x = H.π e x)
    (U : Sum E X → Prop)
    (hCtxPos : 0 < (Fintype.card (JohnsonPayloadContext X K) : ℝ))
    (hFresh :
      ∀ C : JohnsonPayloadContext X K,
        0 < (JohnsonPayloadContext.freshTot H C : ℝ)) :
    (data πEquiv hπ (contextFirstWeight H K)
        (contextFirstWeight_total_pos H K hCtxPos hFresh)).payloadSetMass U =
      ∑ C : JohnsonPayloadContext X K,
        (∑ e : {e : E // JohnsonPayloadContext.freshEdge H C e},
            if U (Sum.inl e.1) then (H.w e.1 : ℝ) else 0) /
          ((Fintype.card (JohnsonPayloadContext X K) : ℝ) *
            (JohnsonPayloadContext.freshTot H C : ℝ)) := by
  classical
  have hnum :
      (∑ c : JohnsonPayloadEdge H K,
          (contextFirstWeight H K c : ℝ) *
            (if U (Sum.inl c.e) then 1 else 0 : ℝ)) =
        ∑ C : JohnsonPayloadContext X K,
          (∑ e : {e : E // JohnsonPayloadContext.freshEdge H C e},
              (H.w e.1 : ℝ) * (if U (Sum.inl e.1) then 1 else 0 : ℝ)) /
            ((Fintype.card (JohnsonPayloadContext X K) : ℝ) *
              (JohnsonPayloadContext.freshTot H C : ℝ)) :=
    contextFirstWeight_payloadRawMass_eq (fun e => U (Sum.inl e))
  have hden :
      (∑ c : JohnsonPayloadEdge H K, (contextFirstWeight H K c : ℝ)) = 1 := by
    simpa using contextFirstWeight_total_eq_one (H := H) (K := K) hCtxPos hFresh
  unfold LocalViewPayloadBundleData.payloadSetMass
  unfold ugEdgeWeightedAvg
  simp [LocalViewPayloadBundleData.compressedUG, LocalViewPayloadBundleData.payloadEdge, data,
    Games.Unique.UG.tot, baseEdge]
  have hnum' :
      (∑ x : JohnsonPayloadEdge H K,
          if U (Sum.inl x.e) then (contextFirstWeight H K x : ℝ) else 0) =
        ∑ C : JohnsonPayloadContext X K,
          (∑ e : {e : E // JohnsonPayloadContext.freshEdge H C e},
              (H.w e.1 : ℝ) * (if U (Sum.inl e.1) then 1 else 0 : ℝ)) /
            ((Fintype.card (JohnsonPayloadContext X K) : ℝ) *
              (JohnsonPayloadContext.freshTot H C : ℝ)) := by
    simpa [mul_comm] using hnum
  calc
    (∑ x : JohnsonPayloadEdge H K,
        if U (Sum.inl x.e) then (contextFirstWeight H K x : ℝ) else 0) /
        (∑ i : JohnsonPayloadEdge H K, (contextFirstWeight H K i : ℝ))
        =
      (∑ C : JohnsonPayloadContext X K,
          (∑ e : {e : E // JohnsonPayloadContext.freshEdge H C e},
              (H.w e.1 : ℝ) * (if U (Sum.inl e.1) then 1 else 0 : ℝ)) /
            ((Fintype.card (JohnsonPayloadContext X K) : ℝ) *
              (JohnsonPayloadContext.freshTot H C : ℝ))) /
        (∑ i : JohnsonPayloadEdge H K, (contextFirstWeight H K i : ℝ)) := by
          exact congrArg
            (fun t => t / (∑ i : JohnsonPayloadEdge H K, (contextFirstWeight H K i : ℝ)))
            hnum'
    _ =
      ∑ C : JohnsonPayloadContext X K,
        (∑ e : {e : E // JohnsonPayloadContext.freshEdge H C e},
            if U (Sum.inl e.1) then (H.w e.1 : ℝ) else 0) /
          ((Fintype.card (JohnsonPayloadContext X K) : ℝ) *
            (JohnsonPayloadContext.freshTot H C : ℝ)) := by
          rw [hden]
          simp

theorem contextFirstWeight_payloadSetMass_eq_avgConditional
    (πEquiv : E → Equiv.Perm Label)
    (hπ : ∀ e x, πEquiv e x = H.π e x)
    (U : Sum E X → Prop)
    (hCtxPos : 0 < (Fintype.card (JohnsonPayloadContext X K) : ℝ))
    (hFresh :
      ∀ C : JohnsonPayloadContext X K,
        0 < (JohnsonPayloadContext.freshTot H C : ℝ)) :
    (data πEquiv hπ (contextFirstWeight H K)
        (contextFirstWeight_total_pos H K hCtxPos hFresh)).payloadSetMass U =
      ∑ C : JohnsonPayloadContext X K,
        ((Fintype.card (JohnsonPayloadContext X K) : ℝ)⁻¹) *
          ((∑ e : {e : E // JohnsonPayloadContext.freshEdge H C e},
              if U (Sum.inl e.1) then (H.w e.1 : ℝ) else 0) /
            (JohnsonPayloadContext.freshTot H C : ℝ)) := by
  classical
  rw [contextFirstWeight_payloadSetMass_eq πEquiv hπ U hCtxPos hFresh]
  refine Finset.sum_congr rfl ?_
  intro C _
  have hCtx_ne : (Fintype.card (JohnsonPayloadContext X K) : ℝ) ≠ 0 :=
    ne_of_gt hCtxPos
  have hFresh_ne : (JohnsonPayloadContext.freshTot H C : ℝ) ≠ 0 :=
    ne_of_gt (hFresh C)
  field_simp [hCtx_ne, hFresh_ne]

omit [Fintype X] [Fintype Label] [DecidableEq Label]
  [Fintype (JohnsonPayloadContext X K)] in
theorem baseEdgeSetMass_le_freshConditionalPayloadMass_add_badMass
    (H : Games.Unique.UG X Label E)
    (C : JohnsonPayloadContext X K)
    (U : E → Prop)
    (hHpos : 0 < (H.tot : ℝ))
    (hFreshC : 0 < (JohnsonPayloadContext.freshTot H C : ℝ)) :
    LocalViewPayloadBundleData.baseEdgeSetMass H U ≤
      (∑ e : {e : E // JohnsonPayloadContext.freshEdge H C e},
          (H.w e.1 : ℝ) * (if U e.1 then 1 else 0 : ℝ)) /
        (JohnsonPayloadContext.freshTot H C : ℝ) +
      LocalViewPayloadBundleData.baseEdgeSetMass H (JohnsonPayloadContext.badEdge H C) := by
  classical
  let freshU : ℝ :=
    ∑ e : {e : E // JohnsonPayloadContext.freshEdge H C e},
      (H.w e.1 : ℝ) * (if U e.1 then 1 else 0 : ℝ)
  let allU : ℝ := ∑ e : E, (H.w e : ℝ) * (if U e then 1 else 0 : ℝ)
  let badW : ℝ :=
    ∑ e : E,
      (H.w e : ℝ) *
        (if JohnsonPayloadContext.badEdge H C e then 1 else 0 : ℝ)
  have hAllU_le : allU ≤ freshU + badW := by
    exact totalPayloadWeight_le_freshPayloadWeight_add_badWeight H C U
  have hFreshU_nonneg : 0 ≤ freshU := by
    refine Finset.sum_nonneg ?_
    intro e _
    exact mul_nonneg (NNReal.coe_nonneg (H.w e.1)) (by
      by_cases hU : U e.1 <;> simp [hU])
  have hbadW_nonneg : 0 ≤ badW := by
    refine Finset.sum_nonneg ?_
    intro e _
    exact mul_nonneg (NNReal.coe_nonneg (H.w e)) (by
      by_cases hbad : JohnsonPayloadContext.badEdge H C e <;> simp [hbad])
  have hsplit :
      (JohnsonPayloadContext.freshTot H C : ℝ) + badW = (H.tot : ℝ) := by
    exact freshTot_add_badWeight_eq_tot H C
  have hFresh_le_tot :
      (JohnsonPayloadContext.freshTot H C : ℝ) ≤ (H.tot : ℝ) := by
    nlinarith
  have hden_ne : (H.tot : ℝ) ≠ 0 := ne_of_gt hHpos
  calc
    LocalViewPayloadBundleData.baseEdgeSetMass H U
        = allU / (H.tot : ℝ) := by
          rfl
    _ ≤ (freshU + badW) / (H.tot : ℝ) := by
          exact div_le_div_of_nonneg_right hAllU_le (le_of_lt hHpos)
    _ = freshU / (H.tot : ℝ) + badW / (H.tot : ℝ) := by
          rw [add_div]
    _ ≤ freshU / (JohnsonPayloadContext.freshTot H C : ℝ) +
        badW / (H.tot : ℝ) := by
          nlinarith [div_le_div_of_nonneg_left hFreshU_nonneg hFreshC hFresh_le_tot]
    _ =
      (∑ e : {e : E // JohnsonPayloadContext.freshEdge H C e},
          (H.w e.1 : ℝ) * (if U e.1 then 1 else 0 : ℝ)) /
        (JohnsonPayloadContext.freshTot H C : ℝ) +
      LocalViewPayloadBundleData.baseEdgeSetMass H (JohnsonPayloadContext.badEdge H C) := by
          unfold LocalViewPayloadBundleData.baseEdgeSetMass ugEdgeWeightedAvg
          dsimp [freshU, badW]

omit [Fintype X] [Fintype Label] [DecidableEq Label]
  [Fintype (JohnsonPayloadContext X K)] in
theorem freshConditionalPayloadMass_le_base_add_badRatio
    (H : Games.Unique.UG X Label E)
    (C : JohnsonPayloadContext X K)
    (U : E → Prop)
    (hHpos : 0 < (H.tot : ℝ))
    {θ : ℝ}
    (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1)
    (hBadC :
      LocalViewPayloadBundleData.baseEdgeSetMass H
        (JohnsonPayloadContext.badEdge H C) ≤ θ)
    (hFreshC : 0 < (JohnsonPayloadContext.freshTot H C : ℝ)) :
    (∑ e : {e : E // JohnsonPayloadContext.freshEdge H C e},
        (H.w e.1 : ℝ) * (if U e.1 then 1 else 0 : ℝ)) /
        (JohnsonPayloadContext.freshTot H C : ℝ)
      ≤
    LocalViewPayloadBundleData.baseEdgeSetMass H U + θ / (1 - θ) := by
  classical
  let freshU : ℝ :=
    ∑ e : {e : E // JohnsonPayloadContext.freshEdge H C e},
      (H.w e.1 : ℝ) * (if U e.1 then 1 else 0 : ℝ)
  let allU : ℝ := ∑ e : E, (H.w e : ℝ) * (if U e then 1 else 0 : ℝ)
  let badW : ℝ :=
    ∑ e : E,
      (H.w e : ℝ) *
        (if JohnsonPayloadContext.badEdge H C e then 1 else 0 : ℝ)
  have hFreshU_le_allU : freshU ≤ allU := by
    exact freshPayloadWeight_le_totalPayloadWeight H C U
  have hAllU_nonneg : 0 ≤ allU := by
    refine Finset.sum_nonneg ?_
    intro e _
    exact mul_nonneg (NNReal.coe_nonneg (H.w e)) (by
      by_cases hU : U e <;> simp [hU])
  have hbadW_le : badW ≤ θ * (H.tot : ℝ) := by
    unfold LocalViewPayloadBundleData.baseEdgeSetMass ugEdgeWeightedAvg at hBadC
    exact (div_le_iff₀ hHpos).mp hBadC
  have hsplit :
      (JohnsonPayloadContext.freshTot H C : ℝ) + badW = (H.tot : ℝ) := by
    exact freshTot_add_badWeight_eq_tot H C
  have hFresh_lower :
      (1 - θ) * (H.tot : ℝ) ≤ (JohnsonPayloadContext.freshTot H C : ℝ) := by
    nlinarith
  have hθden_pos : 0 < 1 - θ := by
    linarith
  have hLower_pos : 0 < (1 - θ) * (H.tot : ℝ) :=
    mul_pos hθden_pos hHpos
  have hbase_le_one :
      LocalViewPayloadBundleData.baseEdgeSetMass H U ≤ 1 :=
    baseEdgeSetMass_le_one H U hHpos
  calc
    (∑ e : {e : E // JohnsonPayloadContext.freshEdge H C e},
        (H.w e.1 : ℝ) * (if U e.1 then 1 else 0 : ℝ)) /
        (JohnsonPayloadContext.freshTot H C : ℝ)
        = freshU / (JohnsonPayloadContext.freshTot H C : ℝ) := by
          rfl
    _ ≤ allU / (JohnsonPayloadContext.freshTot H C : ℝ) := by
          exact div_le_div_of_nonneg_right hFreshU_le_allU (le_of_lt hFreshC)
    _ ≤ allU / ((1 - θ) * (H.tot : ℝ)) := by
          exact div_le_div_of_nonneg_left hAllU_nonneg hLower_pos hFresh_lower
    _ = LocalViewPayloadBundleData.baseEdgeSetMass H U / (1 - θ) := by
          unfold LocalViewPayloadBundleData.baseEdgeSetMass ugEdgeWeightedAvg
          field_simp [ne_of_gt hHpos, ne_of_gt hθden_pos]
          ring
    _ ≤ LocalViewPayloadBundleData.baseEdgeSetMass H U + θ / (1 - θ) := by
          have hmul :
              θ * LocalViewPayloadBundleData.baseEdgeSetMass H U ≤ θ := by
            exact mul_le_of_le_one_right hθ0 hbase_le_one
          calc
            LocalViewPayloadBundleData.baseEdgeSetMass H U / (1 - θ)
                =
              LocalViewPayloadBundleData.baseEdgeSetMass H U +
                θ * LocalViewPayloadBundleData.baseEdgeSetMass H U / (1 - θ) := by
                  field_simp [ne_of_gt hθden_pos]
                  ring
            _ ≤ LocalViewPayloadBundleData.baseEdgeSetMass H U + θ / (1 - θ) := by
                  nlinarith [div_le_div_of_nonneg_right hmul (le_of_lt hθden_pos)]

theorem contextFirstWeight_contextualPayloadMarginalDomination_of_badMass
    (πEquiv : E → Equiv.Perm Label)
    (hπ : ∀ e x, πEquiv e x = H.π e x)
    (hHpos : 0 < (H.tot : ℝ))
    (hCtxPos : 0 < (Fintype.card (JohnsonPayloadContext X K) : ℝ))
    {θ : ℝ}
    (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1)
    (hBad :
      ∀ C : JohnsonPayloadContext X K,
        LocalViewPayloadBundleData.baseEdgeSetMass H
          (JohnsonPayloadContext.badEdge H C) ≤ θ)
    (hFresh :
      ∀ C : JohnsonPayloadContext X K,
        0 < (JohnsonPayloadContext.freshTot H C : ℝ)) :
    (data πEquiv hπ (contextFirstWeight H K)
        (contextFirstWeight_total_pos H K hCtxPos hFresh)).ContextualPayloadMarginalDomination
      context
      (θ / (1 - θ)) := by
  classical
  intro C U
  rw [contextFirstWeight_context_payloadSetMass_eq πEquiv hπ C U hCtxPos hFresh]
  rw [contextFirstWeight_contextMass_eq_inv_card πEquiv hπ C hCtxPos hFresh]
  rw [baseEdgeSetMass_withZeroIdentityLoops_eq (H := H) U]
  have hcond :
      (∑ e : {e : E // JohnsonPayloadContext.freshEdge H C e},
          (H.w e.1 : ℝ) * (if U (Sum.inl e.1) then 1 else 0 : ℝ)) /
          (JohnsonPayloadContext.freshTot H C : ℝ)
        ≤
      LocalViewPayloadBundleData.baseEdgeSetMass H (fun e => U (Sum.inl e)) +
        θ / (1 - θ) :=
    freshConditionalPayloadMass_le_base_add_badRatio H C (fun e => U (Sum.inl e))
      hHpos hθ0 hθ1 (hBad C) (hFresh C)
  have hCtx_ne : (Fintype.card (JohnsonPayloadContext X K) : ℝ) ≠ 0 :=
    ne_of_gt hCtxPos
  have hFresh_ne : (JohnsonPayloadContext.freshTot H C : ℝ) ≠ 0 :=
    ne_of_gt (hFresh C)
  have hinv_nonneg : 0 ≤ ((Fintype.card (JohnsonPayloadContext X K) : ℝ)⁻¹) :=
    inv_nonneg.mpr (le_of_lt hCtxPos)
  calc
    (∑ e : {e : E // JohnsonPayloadContext.freshEdge H C e},
        (H.w e.1 : ℝ) * (if U (Sum.inl e.1) then 1 else 0 : ℝ)) /
        ((Fintype.card (JohnsonPayloadContext X K) : ℝ) *
          (JohnsonPayloadContext.freshTot H C : ℝ))
        =
      ((Fintype.card (JohnsonPayloadContext X K) : ℝ)⁻¹) *
        ((∑ e : {e : E // JohnsonPayloadContext.freshEdge H C e},
            (H.w e.1 : ℝ) * (if U (Sum.inl e.1) then 1 else 0 : ℝ)) /
          (JohnsonPayloadContext.freshTot H C : ℝ)) := by
          field_simp [hCtx_ne, hFresh_ne]
    _ ≤
      ((Fintype.card (JohnsonPayloadContext X K) : ℝ)⁻¹) *
        (LocalViewPayloadBundleData.baseEdgeSetMass H (fun e => U (Sum.inl e)) +
          θ / (1 - θ)) := by
          exact mul_le_mul_of_nonneg_left hcond hinv_nonneg
    _ =
      1 / (Fintype.card (JohnsonPayloadContext X K) : ℝ) *
        (LocalViewPayloadBundleData.baseEdgeSetMass H (fun e => U (Sum.inl e)) +
          θ / (1 - θ)) := by
          ring

theorem contextFirstWeight_payloadMarginalCompleteness_of_badMass
    (πEquiv : E → Equiv.Perm Label)
    (hπ : ∀ e x, πEquiv e x = H.π e x)
    (hHpos : 0 < (H.tot : ℝ))
    (hCtxPos : 0 < (Fintype.card (JohnsonPayloadContext X K) : ℝ))
    {θ : ℝ}
    (hBad :
      ∀ C : JohnsonPayloadContext X K,
        LocalViewPayloadBundleData.baseEdgeSetMass H
          (JohnsonPayloadContext.badEdge H C) ≤ θ)
    (hFresh :
      ∀ C : JohnsonPayloadContext X K,
        0 < (JohnsonPayloadContext.freshTot H C : ℝ)) :
    (data πEquiv hπ (contextFirstWeight H K)
        (contextFirstWeight_total_pos H K hCtxPos hFresh)).PayloadMarginalCompleteness θ := by
  classical
  intro U
  rw [baseEdgeSetMass_withZeroIdentityLoops_eq (H := H) U]
  rw [contextFirstWeight_payloadSetMass_eq_avgConditional πEquiv hπ U hCtxPos hFresh]
  let base : ℝ := LocalViewPayloadBundleData.baseEdgeSetMass H (fun e => U (Sum.inl e))
  let cond : JohnsonPayloadContext X K → ℝ := fun C =>
    (∑ e : {e : E // JohnsonPayloadContext.freshEdge H C e},
      if U (Sum.inl e.1) then (H.w e.1 : ℝ) else 0) /
      (JohnsonPayloadContext.freshTot H C : ℝ)
  let invCtx : ℝ := (Fintype.card (JohnsonPayloadContext X K) : ℝ)⁻¹
  have hCtx_ne : (Fintype.card (JohnsonPayloadContext X K) : ℝ) ≠ 0 :=
    ne_of_gt hCtxPos
  have hbase_le : ∀ C : JohnsonPayloadContext X K, base ≤ cond C + θ := by
    intro C
    have hfixed :=
      baseEdgeSetMass_le_freshConditionalPayloadMass_add_badMass
        H C (fun e => U (Sum.inl e)) hHpos (hFresh C)
    have hbad := hBad C
    dsimp [base, cond]
    calc
      LocalViewPayloadBundleData.baseEdgeSetMass H (fun e => U (Sum.inl e))
          ≤
        (∑ e : {e : E // JohnsonPayloadContext.freshEdge H C e},
            (H.w e.1 : ℝ) * (if U (Sum.inl e.1) then 1 else 0 : ℝ)) /
          (JohnsonPayloadContext.freshTot H C : ℝ) +
        LocalViewPayloadBundleData.baseEdgeSetMass H (JohnsonPayloadContext.badEdge H C) := hfixed
      _ ≤
        (∑ e : {e : E // JohnsonPayloadContext.freshEdge H C e},
            if U (Sum.inl e.1) then (H.w e.1 : ℝ) else 0) /
          (JohnsonPayloadContext.freshTot H C : ℝ) + θ := by
            have hsum_eq :
                (∑ e : {e : E // JohnsonPayloadContext.freshEdge H C e},
                    (H.w e.1 : ℝ) * (if U (Sum.inl e.1) then 1 else 0 : ℝ)) =
                  ∑ e : {e : E // JohnsonPayloadContext.freshEdge H C e},
                    if U (Sum.inl e.1) then (H.w e.1 : ℝ) else 0 := by
              refine Finset.sum_congr rfl ?_
              intro e _
              by_cases hU : U (Sum.inl e.1) <;> simp [hU]
            rw [hsum_eq]
            nlinarith
  have hinv_nonneg : 0 ≤ invCtx :=
    inv_nonneg.mpr (le_of_lt hCtxPos)
  have hsum_base :
      (∑ _C : JohnsonPayloadContext X K, invCtx * base) = base := by
    dsimp [invCtx]
    simp [hCtx_ne]
  have hsum_theta :
      (∑ _C : JohnsonPayloadContext X K, invCtx * θ) = θ := by
    dsimp [invCtx]
    simp [hCtx_ne]
  calc
    base
        = ∑ C : JohnsonPayloadContext X K, invCtx * base := hsum_base.symm
    _ ≤ ∑ C : JohnsonPayloadContext X K, invCtx * (cond C + θ) := by
          refine Finset.sum_le_sum ?_
          intro C _
          exact mul_le_mul_of_nonneg_left (hbase_le C) hinv_nonneg
    _ =
      (∑ C : JohnsonPayloadContext X K, invCtx * cond C) +
        ∑ C : JohnsonPayloadContext X K, invCtx * θ := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl ?_
          intro C _
          ring
    _ = (∑ C : JohnsonPayloadContext X K, invCtx * cond C) + θ := by
          rw [hsum_theta]
    _ =
      (∑ C : JohnsonPayloadContext X K,
        ((Fintype.card (JohnsonPayloadContext X K) : ℝ)⁻¹) *
          ((∑ e : {e : E // JohnsonPayloadContext.freshEdge H C e},
              if U (Sum.inl e.1) then (H.w e.1 : ℝ) else 0) /
            (JohnsonPayloadContext.freshTot H C : ℝ))) + θ := by
          rfl

theorem contextFirstWeight_payloadMarginalCompleteness_of_endpointAtomBound
    (πEquiv : E → Equiv.Perm Label)
    (hπ : ∀ e x, πEquiv e x = H.π e x)
    (hHpos : 0 < (H.tot : ℝ))
    (hCtxPos : 0 < (Fintype.card (JohnsonPayloadContext X K) : ℝ))
    {Δ θ : ℝ}
    (hAtom : H.endpointAtomBound Δ)
    (hθ :
      ∀ C : JohnsonPayloadContext X K,
        (Fintype.card {i : Fin K // i ≠ C.j} : ℝ) * Δ ≤ θ)
    (hθ1 : θ < 1) :
    (data πEquiv hπ (contextFirstWeight H K)
        (contextFirstWeight_total_pos H K hCtxPos
          (fun C =>
            JohnsonPayloadContext.freshTot_pos_of_badMass_lt_one hHpos C
              (lt_of_le_of_lt
                (le_trans
                  (JohnsonPayloadContext.badMass_le_endpointAtomBound hHpos hAtom C)
                  (hθ C))
                hθ1)))).PayloadMarginalCompleteness θ := by
  classical
  let hFresh :
      ∀ C : JohnsonPayloadContext X K,
        0 < (JohnsonPayloadContext.freshTot H C : ℝ) :=
    fun C =>
      JohnsonPayloadContext.freshTot_pos_of_badMass_lt_one hHpos C
        (lt_of_le_of_lt
          (le_trans
            (JohnsonPayloadContext.badMass_le_endpointAtomBound hHpos hAtom C)
            (hθ C))
          hθ1)
  refine
    contextFirstWeight_payloadMarginalCompleteness_of_badMass
      πEquiv hπ hHpos hCtxPos ?_ hFresh
  intro C
  exact le_trans
    (JohnsonPayloadContext.badMass_le_endpointAtomBound hHpos hAtom C)
    (hθ C)

theorem contextFirstWeight_contextualPayloadMarginalDomination_of_endpointAtomBound
    (πEquiv : E → Equiv.Perm Label)
    (hπ : ∀ e x, πEquiv e x = H.π e x)
    (hHpos : 0 < (H.tot : ℝ))
    (hCtxPos : 0 < (Fintype.card (JohnsonPayloadContext X K) : ℝ))
    {Δ θ : ℝ}
    (hAtom : H.endpointAtomBound Δ)
    (hθ :
      ∀ C : JohnsonPayloadContext X K,
        (Fintype.card {i : Fin K // i ≠ C.j} : ℝ) * Δ ≤ θ)
    (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1) :
    (data πEquiv hπ (contextFirstWeight H K)
        (contextFirstWeight_total_pos H K hCtxPos
          (fun C =>
            JohnsonPayloadContext.freshTot_pos_of_badMass_lt_one hHpos C
              (lt_of_le_of_lt
                (le_trans
                  (JohnsonPayloadContext.badMass_le_endpointAtomBound hHpos hAtom C)
                  (hθ C))
                hθ1)))).ContextualPayloadMarginalDomination
      context
      (θ / (1 - θ)) := by
  classical
  let hFresh :
      ∀ C : JohnsonPayloadContext X K,
        0 < (JohnsonPayloadContext.freshTot H C : ℝ) :=
    fun C =>
      JohnsonPayloadContext.freshTot_pos_of_badMass_lt_one hHpos C
        (lt_of_le_of_lt
          (le_trans
            (JohnsonPayloadContext.badMass_le_endpointAtomBound hHpos hAtom C)
            (hθ C))
          hθ1)
  refine
    contextFirstWeight_contextualPayloadMarginalDomination_of_badMass
      πEquiv hπ hHpos hCtxPos hθ0 hθ1 ?_ hFresh
  intro C
  exact le_trans
    (JohnsonPayloadContext.badMass_le_endpointAtomBound hHpos hAtom C)
    (hθ C)

theorem compressedUG_soundness_of_baseSoundness_and_endpointAtomBound
    [Inhabited Label]
    (πEquiv : E → Equiv.Perm Label)
    (hπ : ∀ e x, πEquiv e x = H.π e x)
    (hHpos : 0 < (H.tot : ℝ))
    (hCtxPos : 0 < (Fintype.card (JohnsonPayloadContext X K) : ℝ))
    {Δ θ δ₀ : ℝ}
    (hAtom : H.endpointAtomBound Δ)
    (hθ :
      ∀ C : JohnsonPayloadContext X K,
        (Fintype.card {i : Fin K // i ≠ C.j} : ℝ) * Δ ≤ θ)
    (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1)
    (hbase : ∀ F : X → Label, H.val F ≤ δ₀)
    (ℓ : JohnsonPatch X K → TableLabel Label K) :
    (data πEquiv hπ (contextFirstWeight H K)
        (contextFirstWeight_total_pos H K hCtxPos
          (fun C =>
            JohnsonPayloadContext.freshTot_pos_of_badMass_lt_one hHpos C
              (lt_of_le_of_lt
                (le_trans
                  (JohnsonPayloadContext.badMass_le_endpointAtomBound hHpos hAtom C)
                  (hθ C))
                hθ1)))).compressedUG.val ℓ ≤ δ₀ + θ / (1 - θ) := by
  classical
  let hFresh :
      ∀ C : JohnsonPayloadContext X K,
        0 < (JohnsonPayloadContext.freshTot H C : ℝ) :=
    fun C =>
      JohnsonPayloadContext.freshTot_pos_of_badMass_lt_one hHpos C
        (lt_of_le_of_lt
          (le_trans
            (JohnsonPayloadContext.badMass_le_endpointAtomBound hHpos hAtom C)
            (hθ C))
          hθ1)
  have hmarginal :
      (data πEquiv hπ (contextFirstWeight H K)
          (contextFirstWeight_total_pos H K hCtxPos hFresh)).ContextualPayloadMarginalDomination
        context
        (θ / (1 - θ)) :=
    contextFirstWeight_contextualPayloadMarginalDomination_of_endpointAtomBound
      πEquiv hπ hHpos hCtxPos hAtom hθ hθ0 hθ1
  exact
    compressedUG_soundness_of_contextualPayloadMarginalDomination
      πEquiv hπ (contextFirstWeight H K)
      (contextFirstWeight_total_pos H K hCtxPos hFresh)
      hHpos hmarginal hbase ℓ

theorem compressedUG_completeness_of_baseCompleteness_and_endpointAtomBound
    (πEquiv : E → Equiv.Perm Label)
    (hπ : ∀ e x, πEquiv e x = H.π e x)
    (hHpos : 0 < (H.tot : ℝ))
    (hCtxPos : 0 < (Fintype.card (JohnsonPayloadContext X K) : ℝ))
    {Δ θ ε₀ ε : ℝ}
    (hAtom : H.endpointAtomBound Δ)
    (hθ :
      ∀ C : JohnsonPayloadContext X K,
        (Fintype.card {i : Fin K // i ≠ C.j} : ℝ) * Δ ≤ θ)
    (hθ1 : θ < 1)
    (hbudget : ε₀ + θ ≤ ε)
    (hbaseComplete : ∃ F : X → Label, 1 - ε₀ < H.val F) :
    ∃ ℓ : JohnsonPatch X K → TableLabel Label K,
      1 - ε <
        (data πEquiv hπ (contextFirstWeight H K)
          (contextFirstWeight_total_pos H K hCtxPos
            (fun C =>
              JohnsonPayloadContext.freshTot_pos_of_badMass_lt_one hHpos C
                (lt_of_le_of_lt
                  (le_trans
                    (JohnsonPayloadContext.badMass_le_endpointAtomBound hHpos hAtom C)
                    (hθ C))
                  hθ1)))).compressedUG.val ℓ := by
  classical
  let hFresh :
      ∀ C : JohnsonPayloadContext X K,
        0 < (JohnsonPayloadContext.freshTot H C : ℝ) :=
    fun C =>
      JohnsonPayloadContext.freshTot_pos_of_badMass_lt_one hHpos C
        (lt_of_le_of_lt
          (le_trans
            (JohnsonPayloadContext.badMass_le_endpointAtomBound hHpos hAtom C)
            (hθ C))
          hθ1)
  let D : LocalViewPayloadBundleData H.withZeroIdentityLoops K :=
    data πEquiv hπ (contextFirstWeight H K)
      (contextFirstWeight_total_pos H K hCtxPos hFresh)
  have hmarginalComplete :
      D.PayloadMarginalCompleteness θ := by
    dsimp [D]
    exact
      contextFirstWeight_payloadMarginalCompleteness_of_endpointAtomBound
        πEquiv hπ hHpos hCtxPos hAtom hθ hθ1
  have hHpos_aug : 0 < (H.withZeroIdentityLoops.tot : ℝ) := by
    simpa using hHpos
  have hpayloadComplete :
      D.PayloadSamplerCompleteness θ :=
    D.payloadSamplerCompleteness_of_marginalCompleteness hHpos_aug hmarginalComplete
  have hcons : D.NonpayloadAlwaysSat := by
    dsimp [D]
    exact nonpayloadAlwaysSat πEquiv hπ (contextFirstWeight H K)
      (contextFirstWeight_total_pos H K hCtxPos hFresh)
  rcases hbaseComplete with ⟨F, hF⟩
  refine ⟨D.restrictLabel F, ?_⟩
  let payloadAvg : ℝ :=
    ugEdgeWeightedAvg D.compressedUG
      (fun c => if H.withZeroIdentityLoops.sat F (D.payloadEdge c) then 1 else 0)
  have hpayload_le_val :
      payloadAvg ≤ D.compressedUG.val (D.restrictLabel F) := by
    exact D.sampledPayloadAcceptance_le_honestCompressedValue hcons F
  have hbase_le_payload :
      H.withZeroIdentityLoops.val F ≤ payloadAvg + θ := by
    simpa [LocalViewPayloadBundleData.PayloadSamplerCompleteness, payloadAvg] using
      hpayloadComplete F
  have hF_aug : 1 - ε₀ < H.withZeroIdentityLoops.val F := by
    simp [hF]
  linarith

end JohnsonPayloadSampler

end

end UniqueGames.ConstantRegime
