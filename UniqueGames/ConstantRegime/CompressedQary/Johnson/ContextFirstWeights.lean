import UniqueGames.ConstantRegime.CompressedQary.Johnson.PayloadSampler

/-!
# UniqueGames.ConstantRegime.CompressedQary.Johnson.ContextFirstWeights

Context-first weights for the finite Johnson payload sampler.

The context-wise soundness route needs the payload edge distribution to be controlled inside each
fixed nonpayload context.  The weights in this file sample a context first and then sample a base
edge conditioned on being fresh for that context.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

open scoped BigOperators

namespace JohnsonPayloadContext

variable {X Label E : Type} {K : ℕ}

/--
A base edge is fresh for a Johnson context if neither endpoint appears among the nonpayload
context points.
-/
def freshEdge
    (H : Games.Unique.UG X Label E) (C : JohnsonPayloadContext X K) (e : E) : Prop :=
  ∀ i : {i : Fin K // i ≠ C.j},
    C.core i ≠ H.src e ∧ C.core i ≠ H.tgt e

/-- Total base-edge weight of edges fresh for a context. -/
def freshTot
    [Fintype E]
    (H : Games.Unique.UG X Label E) (C : JohnsonPayloadContext X K) : NNReal :=
  ∑ e : E, if freshEdge H C e then H.w e else 0

theorem freshTot_eq_sum_subtype
    [Fintype E]
    (H : Games.Unique.UG X Label E) (C : JohnsonPayloadContext X K) :
    freshTot H C = ∑ e : {e : E // freshEdge H C e}, H.w e := by
  classical
  rw [freshTot]
  rw [← Finset.sum_filter]
  rw [← Finset.sum_subtype_eq_sum_filter (s := Finset.univ)
    (f := fun e : E => H.w e) (p := freshEdge H C)]
  simp

@[simp]
theorem freshEdge_ofPayloadEdge
    (c : JohnsonPayloadEdge H K) :
    freshEdge H (ofPayloadEdge c) c.e := by
  intro i
  exact ⟨source_fresh_ofPayloadEdge c i, target_fresh_ofPayloadEdge c i⟩

end JohnsonPayloadContext

namespace JohnsonPayloadEdge

variable {X Label E : Type} {H : Games.Unique.UG X Label E} {K : ℕ}

/--
Rebuild the unique Johnson payload edge obtained by inserting a fresh base edge into a fixed
nonpayload context.
-/
def ofContextFreshEdge
    (C : JohnsonPayloadContext X K)
    (e : E)
    (hfresh : JohnsonPayloadContext.freshEdge H C e) :
    JohnsonPayloadEdge H K where
  e := e
  j := C.j
  left := C.insertPatch (H.src e) (fun i => (hfresh i).1)
  left_payload := by
    simp
  target_fresh := by
    intro i hi
    rw [C.insertPatch_nonpayload (H.src e) (fun i => (hfresh i).1) hi]
    exact (hfresh ⟨i, hi⟩).2

@[simp]
theorem ofPayloadEdge_ofContextFreshEdge
    (C : JohnsonPayloadContext X K)
    (e : E)
    (hfresh : JohnsonPayloadContext.freshEdge H C e) :
    JohnsonPayloadContext.ofPayloadEdge (ofContextFreshEdge C e hfresh) = C := by
  cases C with
  | mk j core core_inj =>
      simp [ofContextFreshEdge, JohnsonPayloadContext.ofPayloadEdge]
      funext i
      exact JohnsonPayloadContext.insertPatch_nonpayload
        ({ j := j, core := core, core_inj := core_inj } : JohnsonPayloadContext X K)
        (H.src e) (fun i => (hfresh i).1) i.2

@[simp]
theorem ofContextFreshEdge_e
    (C : JohnsonPayloadContext X K)
    (e : E)
    (hfresh : JohnsonPayloadContext.freshEdge H C e) :
    (ofContextFreshEdge C e hfresh).e = e :=
  rfl

/--
Product-subtype version of the context/fresh-edge representation.
-/
def equivContextFreshEdgeSubtype :
    JohnsonPayloadEdge H K ≃
      {p : JohnsonPayloadContext X K × E //
        JohnsonPayloadContext.freshEdge H p.1 p.2} where
  toFun c :=
    ⟨(JohnsonPayloadContext.ofPayloadEdge c, c.e),
      JohnsonPayloadContext.freshEdge_ofPayloadEdge c⟩
  invFun r :=
    ofContextFreshEdge r.1.1 r.1.2 r.2
  left_inv c := by
    change
      ofContextFreshEdge (JohnsonPayloadContext.ofPayloadEdge c) c.e
          (JohnsonPayloadContext.freshEdge_ofPayloadEdge c) =
        c
    cases c with
    | mk e j left left_payload target_fresh =>
        cases left with
        | mk point inj =>
            simp [ofContextFreshEdge, JohnsonPayloadContext.ofPayloadEdge]
            apply JohnsonPatch.ext
            funext i
            by_cases hi : i = j
            · rw [hi]
              simp [JohnsonPayloadContext.insertPatch, JohnsonPayloadContext.insertPoint]
              exact left_payload.symm
            · simp [JohnsonPayloadContext.insertPatch, JohnsonPayloadContext.insertPoint, hi]
  right_inv r := by
    cases r with
    | mk p hp =>
        cases p with
        | mk C e =>
            apply Subtype.ext
            apply Prod.ext
            · simp
            · rfl

/-- A product subtype of fresh context-edge pairs is the same as a dependent context sigma. -/
def contextFreshSubtypeEquivSigma :
    {p : JohnsonPayloadContext X K × E //
      JohnsonPayloadContext.freshEdge H p.1 p.2} ≃
      Σ C : JohnsonPayloadContext X K,
        {e : E // JohnsonPayloadContext.freshEdge H C e} where
  toFun p := ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
  invFun p := ⟨(p.1, p.2.1), p.2.2⟩
  left_inv p := by
    cases p with
    | mk p hp =>
        cases p
        rfl
  right_inv p := by
    cases p with
    | mk C eFresh =>
        cases eFresh
        rfl

/--
Johnson payload edges are equivalently a context together with a base edge fresh for that context.
-/
def equivContextFreshEdge :
    JohnsonPayloadEdge H K ≃
      Σ C : JohnsonPayloadContext X K,
        {e : E // JohnsonPayloadContext.freshEdge H C e} :=
  equivContextFreshEdgeSubtype.trans contextFreshSubtypeEquivSigma

end JohnsonPayloadEdge

namespace JohnsonPayloadSampler

variable {X Label E : Type}

/--
Context-first Johnson edge weights.

These weights sample a context uniformly and then sample a fresh base edge according to the base
edge weights conditioned on freshness for that context.
-/
def contextFirstWeight
    [Fintype E]
    (H : Games.Unique.UG X Label E) (K : ℕ)
    [Fintype (JohnsonPayloadContext X K)] :
    JohnsonPayloadEdge H K → NNReal :=
  fun c =>
    H.w c.e /
      ((Fintype.card (JohnsonPayloadContext X K) : NNReal) *
        JohnsonPayloadContext.freshTot H (JohnsonPayloadContext.ofPayloadEdge c))

theorem contextFirstWeight_equivContextFreshEdge_symm
    (H : Games.Unique.UG X Label E) (K : ℕ)
    [Fintype E] [Fintype (JohnsonPayloadContext X K)]
    (p : Σ C : JohnsonPayloadContext X K,
        {e : E // JohnsonPayloadContext.freshEdge H C e}) :
    (contextFirstWeight H K
        ((JohnsonPayloadEdge.equivContextFreshEdge (H := H) (K := K)).symm p) : ℝ) =
      (H.w p.2.1 : ℝ) /
        ((Fintype.card (JohnsonPayloadContext X K) : ℝ) *
          (JohnsonPayloadContext.freshTot H p.1 : ℝ)) := by
  cases p with
  | mk C eFresh =>
      cases eFresh with
      | mk e hfresh =>
          simp [contextFirstWeight, JohnsonPayloadEdge.equivContextFreshEdge,
            JohnsonPayloadEdge.equivContextFreshEdgeSubtype,
            JohnsonPayloadEdge.contextFreshSubtypeEquivSigma]

theorem contextFirstWeight_contextFreshEdge_sum_eq_inv_card
    (H : Games.Unique.UG X Label E) (K : ℕ)
    [Fintype E] [Fintype (JohnsonPayloadContext X K)]
    (C : JohnsonPayloadContext X K)
    (hCtxPos : 0 < (Fintype.card (JohnsonPayloadContext X K) : ℝ))
    (hFreshC : 0 < (JohnsonPayloadContext.freshTot H C : ℝ)) :
    (∑ e : {e : E // JohnsonPayloadContext.freshEdge H C e},
        (H.w e.1 : ℝ) /
          ((Fintype.card (JohnsonPayloadContext X K) : ℝ) *
            (JohnsonPayloadContext.freshTot H C : ℝ))) =
      1 / (Fintype.card (JohnsonPayloadContext X K) : ℝ) := by
  classical
  rw [← Finset.sum_div]
  have hsum :
      (∑ e : {e : E // JohnsonPayloadContext.freshEdge H C e}, (H.w e.1 : ℝ)) =
        (JohnsonPayloadContext.freshTot H C : ℝ) := by
    rw [← NNReal.coe_sum]
    exact congrArg (fun x : NNReal => (x : ℝ))
      (JohnsonPayloadContext.freshTot_eq_sum_subtype H C).symm
  rw [hsum]
  have hCtx_ne : (Fintype.card (JohnsonPayloadContext X K) : ℝ) ≠ 0 :=
    ne_of_gt hCtxPos
  have hFresh_ne : (JohnsonPayloadContext.freshTot H C : ℝ) ≠ 0 :=
    ne_of_gt hFreshC
  field_simp [hCtx_ne, hFresh_ne]

/-- Context-first weights are normalized to total mass one. -/
theorem contextFirstWeight_total_eq_one
    (H : Games.Unique.UG X Label E) (K : ℕ)
    [Fintype X] [Fintype E] [Fintype (JohnsonPayloadContext X K)]
    (hCtxPos : 0 < (Fintype.card (JohnsonPayloadContext X K) : ℝ))
    (hFresh :
      ∀ C : JohnsonPayloadContext X K,
        0 < (JohnsonPayloadContext.freshTot H C : ℝ)) :
    ((∑ c : JohnsonPayloadEdge H K, contextFirstWeight H K c) : ℝ) = 1 := by
  classical
  let e :
      JohnsonPayloadEdge H K ≃
        Σ C : JohnsonPayloadContext X K,
          {e : E // JohnsonPayloadContext.freshEdge H C e} :=
    JohnsonPayloadEdge.equivContextFreshEdge
  have hsum_equiv :
      (∑ c : JohnsonPayloadEdge H K, (contextFirstWeight H K c : ℝ)) =
        ∑ p : Σ C : JohnsonPayloadContext X K,
            {e : E // JohnsonPayloadContext.freshEdge H C e},
          (H.w p.2.1 : ℝ) /
            ((Fintype.card (JohnsonPayloadContext X K) : ℝ) *
              (JohnsonPayloadContext.freshTot H p.1 : ℝ)) := by
    symm
    refine Fintype.sum_equiv e.symm
      (fun p =>
        (H.w p.2.1 : ℝ) /
          ((Fintype.card (JohnsonPayloadContext X K) : ℝ) *
            (JohnsonPayloadContext.freshTot H p.1 : ℝ)))
      (fun c => (contextFirstWeight H K c : ℝ)) ?_
    intro p
    exact (contextFirstWeight_equivContextFreshEdge_symm H K p).symm
  calc
    ((∑ c : JohnsonPayloadEdge H K, contextFirstWeight H K c) : ℝ)
        = ∑ c : JohnsonPayloadEdge H K, (contextFirstWeight H K c : ℝ) := by
          simp
    _ =
      ∑ p : Σ C : JohnsonPayloadContext X K,
          {e : E // JohnsonPayloadContext.freshEdge H C e},
        (H.w p.2.1 : ℝ) /
          ((Fintype.card (JohnsonPayloadContext X K) : ℝ) *
            (JohnsonPayloadContext.freshTot H p.1 : ℝ)) := hsum_equiv
    _ =
      ∑ C : JohnsonPayloadContext X K,
        ∑ e : {e : E // JohnsonPayloadContext.freshEdge H C e},
          (H.w e.1 : ℝ) /
            ((Fintype.card (JohnsonPayloadContext X K) : ℝ) *
              (JohnsonPayloadContext.freshTot H C : ℝ)) := by
          rw [Fintype.sum_sigma]
    _ = ∑ _C : JohnsonPayloadContext X K,
          1 / (Fintype.card (JohnsonPayloadContext X K) : ℝ) := by
          refine Finset.sum_congr rfl ?_
          intro C _
          exact contextFirstWeight_contextFreshEdge_sum_eq_inv_card H K C hCtxPos (hFresh C)
    _ = 1 := by
          have hCtx_ne : (Fintype.card (JohnsonPayloadContext X K) : ℝ) ≠ 0 :=
            ne_of_gt hCtxPos
          simp [hCtx_ne]

/-- Context-first weights have positive total mass when every context has positive fresh mass. -/
theorem contextFirstWeight_total_pos
    (H : Games.Unique.UG X Label E) (K : ℕ)
    [Fintype X] [Fintype E] [Fintype (JohnsonPayloadContext X K)]
    (hCtxPos : 0 < (Fintype.card (JohnsonPayloadContext X K) : ℝ))
    (hFresh :
      ∀ C : JohnsonPayloadContext X K,
        0 < (JohnsonPayloadContext.freshTot H C : ℝ)) :
    0 < ((∑ c : JohnsonPayloadEdge H K, contextFirstWeight H K c) : ℝ) := by
  classical
  have hCtxNat : 0 < Fintype.card (JohnsonPayloadContext X K) := by
    exact_mod_cast hCtxPos
  rcases Fintype.card_pos_iff.mp hCtxNat with ⟨C⟩
  have hFreshNN : 0 < JohnsonPayloadContext.freshTot H C := by
    exact_mod_cast hFresh C
  rw [JohnsonPayloadContext.freshTot] at hFreshNN
  rcases (Finset.sum_pos_iff.mp hFreshNN) with ⟨e, _, hepos⟩
  by_cases hfresh : JohnsonPayloadContext.freshEdge H C e
  · have hwpos : 0 < H.w e := by
      simpa [hfresh] using hepos
    let c : JohnsonPayloadEdge H K := JohnsonPayloadEdge.ofContextFreshEdge C e hfresh
    refine Finset.sum_pos' ?_ ⟨c, Finset.mem_univ c, ?_⟩
    · intro c _
      exact NNReal.coe_nonneg _
    · have hden_pos :
          0 <
            (((Fintype.card (JohnsonPayloadContext X K) : NNReal) *
              JohnsonPayloadContext.freshTot H C) : ℝ) := by
        exact mul_pos hCtxPos (hFresh C)
      have hnum_pos : 0 < (H.w e : ℝ) := by
        exact_mod_cast hwpos
      have hctx :
          JohnsonPayloadContext.ofPayloadEdge c = C := by
        dsimp [c]
        cases C with
        | mk j core core_inj =>
            simp [JohnsonPayloadEdge.ofContextFreshEdge, JohnsonPayloadContext.ofPayloadEdge]
            funext i
            exact JohnsonPayloadContext.insertPatch_nonpayload
              ({ j := j, core := core, core_inj := core_inj } : JohnsonPayloadContext X K)
              (H.src e) (fun i => (hfresh i).1) i.2
      dsimp [contextFirstWeight, c]
      rw [hctx]
      exact div_pos (by simpa using hnum_pos) hden_pos
  · simp [hfresh] at hepos

end JohnsonPayloadSampler

end

end UniqueGames.ConstantRegime
