import UniqueGames.ConstantRegime.CompressedQary.Johnson.ContextFirstWeights
import UniqueGames.ConstantRegime.CompressedQary.LocalView.Sampler

/-!
# UniqueGames.ConstantRegime.CompressedQary.Johnson.EndpointAtom

Endpoint atom bounds for the finite Johnson context-first sampler.

If no base vertex carries too much endpoint mass, then every fixed Johnson context excludes only a
small amount of base-edge mass.  This supplies the `hBad` hypothesis used by the context-first
weighted sampler theorem.
-/

namespace Games.Unique

namespace UG

variable {X Label E : Type}

/-- No single base vertex is too likely to appear as a source or target endpoint. -/
def endpointAtomBound
    [Fintype E]
    (H : UG X Label E) (Δ : ℝ) : Prop :=
  ∀ x : X,
    UniqueGames.ConstantRegime.LocalViewPayloadBundleData.baseEdgeSetMass H
      (fun e => H.src e = x ∨ H.tgt e = x) ≤ Δ

end UG

end Games.Unique

namespace UniqueGames.ConstantRegime

noncomputable section

open scoped BigOperators

namespace JohnsonPayloadContext

variable {X Label E : Type} {H : Games.Unique.UG X Label E} {K : ℕ}

/-- Bad edges are precisely the base edges that are not fresh for the context. -/
def badEdge
    (H : Games.Unique.UG X Label E) (C : JohnsonPayloadContext X K) (e : E) : Prop :=
  ¬ freshEdge H C e

lemma badEdgeIndicator_le_endpointIndicatorSum
    (H : Games.Unique.UG X Label E) (C : JohnsonPayloadContext X K) (e : E) :
    (if badEdge H C e then 1 else 0 : ℝ) ≤
      ∑ i : {i : Fin K // i ≠ C.j},
        (if H.src e = C.core i ∨ H.tgt e = C.core i then 1 else 0 : ℝ) := by
  classical
  by_cases hbad : badEdge H C e
  · have hex :
        ∃ i : {i : Fin K // i ≠ C.j},
          ¬ (C.core i ≠ H.src e ∧ C.core i ≠ H.tgt e) := by
      exact not_forall.mp hbad
    rcases hex with ⟨i, hi⟩
    have hend : H.src e = C.core i ∨ H.tgt e = C.core i := by
      by_cases hsrc : C.core i = H.src e
      · exact Or.inl hsrc.symm
      · have htgt : C.core i = H.tgt e := by
          by_contra htgt
          exact hi ⟨hsrc, htgt⟩
        exact Or.inr htgt.symm
    have hterm :
        (if H.src e = C.core i ∨ H.tgt e = C.core i then 1 else 0 : ℝ) = 1 := by
      simp [hend]
    have hnonneg :
        ∀ j ∈ (Finset.univ : Finset {i : Fin K // i ≠ C.j}),
          0 ≤
            (if H.src e = C.core j ∨ H.tgt e = C.core j then 1 else 0 : ℝ) := by
      intro j _
      split <;> norm_num
    calc
      (if badEdge H C e then 1 else 0 : ℝ) = 1 := by
        simp [hbad]
      _ =
        (if H.src e = C.core i ∨ H.tgt e = C.core i then 1 else 0 : ℝ) := hterm.symm
      _ ≤
        ∑ j : {i : Fin K // i ≠ C.j},
          (if H.src e = C.core j ∨ H.tgt e = C.core j then 1 else 0 : ℝ) :=
        Finset.single_le_sum hnonneg (Finset.mem_univ i)
  · have hnonneg :
        0 ≤
          ∑ i : {i : Fin K // i ≠ C.j},
            (if H.src e = C.core i ∨ H.tgt e = C.core i then 1 else 0 : ℝ) := by
      refine Finset.sum_nonneg ?_
      intro i _
      split <;> norm_num
    simp [hbad]

/--
Union bound: if every endpoint atom has mass at most `Δ`, then the mass of edges that are not
fresh for a context is at most the number of nonpayload coordinates times `Δ`.
-/
theorem badMass_le_endpointAtomBound
    [Fintype E]
    (hHpos : 0 < (H.tot : ℝ))
    {Δ : ℝ}
    (hAtom : H.endpointAtomBound Δ)
    (C : JohnsonPayloadContext X K) :
    LocalViewPayloadBundleData.baseEdgeSetMass H (badEdge H C)
      ≤ (Fintype.card {i : Fin K // i ≠ C.j} : ℝ) * Δ := by
  classical
  calc
    LocalViewPayloadBundleData.baseEdgeSetMass H (badEdge H C)
        ≤
      ugEdgeWeightedAvg H
        (fun e =>
          ∑ i : {i : Fin K // i ≠ C.j},
            (if H.src e = C.core i ∨ H.tgt e = C.core i then 1 else 0 : ℝ)) := by
          unfold LocalViewPayloadBundleData.baseEdgeSetMass
          exact ugEdgeWeightedAvg_mono H hHpos
            (badEdgeIndicator_le_endpointIndicatorSum H C)
    _ =
      ∑ i : {i : Fin K // i ≠ C.j},
        LocalViewPayloadBundleData.baseEdgeSetMass H
          (fun e => H.src e = C.core i ∨ H.tgt e = C.core i) := by
          unfold LocalViewPayloadBundleData.baseEdgeSetMass
          rw [ugEdgeWeightedAvg_finsetSum H Finset.univ
            (fun i e =>
              (if H.src e = C.core i ∨ H.tgt e = C.core i then 1 else 0 : ℝ))]
          refine Finset.sum_congr rfl ?_
          intro i _
          apply congrArg (ugEdgeWeightedAvg H)
          funext e
          by_cases h : H.src e = C.core i ∨ H.tgt e = C.core i <;> simp [h]
    _ ≤ ∑ _i : {i : Fin K // i ≠ C.j}, Δ := by
          refine Finset.sum_le_sum ?_
          intro i _
          exact hAtom (C.core i)
    _ = (Fintype.card {i : Fin K // i ≠ C.j} : ℝ) * Δ := by
          simp

/-- If a context excludes less than all base-edge mass, then it has positive fresh total. -/
theorem freshTot_pos_of_badMass_lt_one
    [Fintype E]
    (hHpos : 0 < (H.tot : ℝ))
    (C : JohnsonPayloadContext X K)
    (hbad :
      LocalViewPayloadBundleData.baseEdgeSetMass H (badEdge H C) < 1) :
    0 < (freshTot H C : ℝ) := by
  classical
  by_contra hnot
  have hfresh_nonneg : 0 ≤ (freshTot H C : ℝ) := NNReal.coe_nonneg _
  have hfresh_real_zero : (freshTot H C : ℝ) = 0 :=
    le_antisymm (le_of_not_gt hnot) hfresh_nonneg
  have hfresh_zero : freshTot H C = 0 := by
    exact NNReal.coe_eq_zero.mp hfresh_real_zero
  rw [freshTot] at hfresh_zero
  have hzero_each :
      ∀ e : E, (if freshEdge H C e then H.w e else 0) = 0 := by
    intro e
    exact (Finset.sum_eq_zero_iff.mp hfresh_zero) e (Finset.mem_univ e)
  have hnum :
      (∑ e : E, (H.w e : ℝ) * (if badEdge H C e then 1 else 0 : ℝ)) =
        ∑ e : E, (H.w e : ℝ) := by
    refine Finset.sum_congr rfl ?_
    intro e _
    by_cases hbad_e : badEdge H C e
    · simp [hbad_e]
    · have hfresh_e : freshEdge H C e := by
        by_contra hfresh_e
        exact hbad_e hfresh_e
      have hw_zero : H.w e = 0 := by
        simpa [hfresh_e] using hzero_each e
      simp [hbad_e, hw_zero]
  have hbad_eq_one :
      LocalViewPayloadBundleData.baseEdgeSetMass H (badEdge H C) = 1 := by
    unfold LocalViewPayloadBundleData.baseEdgeSetMass ugEdgeWeightedAvg
    rw [hnum]
    have hden_ne : (H.tot : ℝ) ≠ 0 := ne_of_gt hHpos
    have htot :
        (∑ e : E, (H.w e : ℝ)) = (H.tot : ℝ) := by
      simp [Games.Unique.UG.tot]
    rw [htot]
    field_simp [hden_ne]
  linarith

end JohnsonPayloadContext

end

end UniqueGames.ConstantRegime
