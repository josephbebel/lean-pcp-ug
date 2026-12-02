import UniqueGames.ConstantRegime.CompressedQary.Payload.BundleSoundness

/-!
# UniqueGames.ConstantRegime.CompressedQary.Payload.BundleGreedy

Generic greedy extraction from a one-step accepted-payload decoder.

If every currently uncovered accepted edge set of mass greater than `α` contains a global
payload labeling explaining at least `β` mass, then a bounded list covers all but `α` mass.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace PayloadBundleUG

variable {V Label E : Type} [Fintype V] [Fintype E] [DecidableEq Label]
variable {H : Games.Unique.UG V Label E} {K : ℕ}
variable {α β : ℝ}

/-- Indicator for an arbitrary compressed-edge set. -/
def edgeSetIndicator
    (S : PayloadBundleUG H K) (U : S.EdgeC → Prop) (c : S.EdgeC) : ℝ :=
  if U c then 1 else 0

/-- Normalized compressed-edge mass of an arbitrary edge set. -/
def edgeMass
    (S : PayloadBundleUG H K) (U : S.EdgeC → Prop) : ℝ :=
  let : Fintype S.EdgeC := S.fintypeEdgeC
  ugEdgeWeightedAvg S.game (S.edgeSetIndicator U)

lemma edgeSetIndicator_nonneg
    (S : PayloadBundleUG H K) (U : S.EdgeC → Prop) (c : S.EdgeC) :
    0 ≤ S.edgeSetIndicator U c := by
  unfold edgeSetIndicator
  split <;> norm_num

lemma edgeMass_nonneg
    (S : PayloadBundleUG H K) (U : S.EdgeC → Prop) :
    0 ≤ S.edgeMass U := by
  let : Fintype S.EdgeC := S.fintypeEdgeC
  unfold edgeMass ugEdgeWeightedAvg
  exact div_nonneg
    (Finset.sum_nonneg fun c _ =>
      mul_nonneg (NNReal.coe_nonneg (S.game.w c)) (S.edgeSetIndicator_nonneg U c))
    (le_of_lt S.gameTotPos)

lemma edgeMass_mono
    (S : PayloadBundleUG H K) {U W : S.EdgeC → Prop}
    (hsub : ∀ c, U c → W c) :
    S.edgeMass U ≤ S.edgeMass W := by
  let : Fintype S.EdgeC := S.fintypeEdgeC
  unfold edgeMass
  refine ugEdgeWeightedAvg_mono S.game S.gameTotPos ?_
  intro c
  unfold edgeSetIndicator
  by_cases hU : U c
  · have hW : W c := hsub c hU
    simp [hU, hW]
  · have hnonneg : 0 ≤ S.edgeSetIndicator W c := S.edgeSetIndicator_nonneg W c
    simpa [edgeSetIndicator, hU] using hnonneg

lemma edgeMass_le_one
    (S : PayloadBundleUG H K) (U : S.EdgeC → Prop) :
    S.edgeMass U ≤ 1 := by
  let : Fintype S.EdgeC := S.fintypeEdgeC
  unfold edgeMass ugEdgeWeightedAvg
  have hsum :
      ∑ c : S.EdgeC, (S.game.w c : ℝ) * S.edgeSetIndicator U c ≤
        (S.game.tot : ℝ) := by
    rw [Games.Unique.UG.tot, NNReal.coe_sum]
    refine Finset.sum_le_sum ?_
    intro c _
    unfold edgeSetIndicator
    by_cases hU : U c
    · simp [hU]
    · simp [hU]
  have hden_ne : (S.game.tot : ℝ) ≠ 0 := ne_of_gt S.gameTotPos
  have hdiv :
      (∑ c : S.EdgeC, (S.game.w c : ℝ) * S.edgeSetIndicator U c) /
          (S.game.tot : ℝ)
        ≤ (S.game.tot : ℝ) / (S.game.tot : ℝ) :=
    div_le_div_of_nonneg_right hsum (le_of_lt S.gameTotPos)
  rwa [div_self hden_ne] at hdiv

lemma edgeMass_split_payload
    (S : PayloadBundleUG H K) (U : S.EdgeC → Prop) (F : V → Label) :
    S.edgeMass U =
      S.edgeMass (fun c => U c ∧ S.payloadSat F c) +
        S.edgeMass (fun c => U c ∧ ¬ S.payloadSat F c) := by
  let : Fintype S.EdgeC := S.fintypeEdgeC
  unfold edgeMass
  rw [← ugEdgeWeightedAvg_add]
  refine congrArg (ugEdgeWeightedAvg S.game) ?_
  funext c
  unfold edgeSetIndicator
  by_cases hU : U c
  · by_cases hP : S.payloadSat F c <;> simp [hU, hP]
  · simp [hU]

/-- One-step decoder: any accepted compressed-edge set of mass greater than `α` has a global
payload labeling explaining at least `β` of its mass. -/
def OneStepAcceptedPayloadDecoder
    (S : PayloadBundleUG H K) (α β : ℝ) : Prop :=
  ∀ ℓ : S.View → TableLabel Label K,
    ∀ U : S.EdgeC → Prop,
      α < S.edgeMass U →
        (∀ c, U c → S.game.sat ℓ c) →
          ∃ F : V → Label,
            β ≤ S.edgeMass (fun c => U c ∧ S.payloadSat F c)

lemma acceptedPayloadUncoveredMass_eq_edgeMass
    {L : ℕ}
    (S : PayloadBundleUG H K)
    (ℓ : S.View → TableLabel Label K)
    (Fs : Fin L → V → Label) :
    S.acceptedPayloadUncoveredMass ℓ Fs =
      S.edgeMass
        (fun c => S.game.sat ℓ c ∧ ∀ r : Fin L, ¬ S.payloadSat (Fs r) c) := by
  let : Fintype S.EdgeC := S.fintypeEdgeC
  unfold acceptedPayloadUncoveredMass edgeMass
  refine congrArg (ugEdgeWeightedAvg S.game) ?_
  funext c
  unfold acceptedPayloadUncoveredIndicator edgeSetIndicator
  simp

theorem exists_payloadList_cover_of_oneStepAcceptedPayloadDecoder_aux
    [Nonempty Label]
    (S : PayloadBundleUG H K)
    (hone : OneStepAcceptedPayloadDecoder S α β)
    (ℓ : S.View → TableLabel Label K)
    (U : S.EdgeC → Prop)
    (hacc : ∀ c, U c → S.game.sat ℓ c) :
    ∀ N : ℕ,
      S.edgeMass U < (N : ℝ) * β →
        ∃ Fs : Fin N → V → Label,
          S.edgeMass
            (fun c => U c ∧ ∀ r : Fin N, ¬ S.payloadSat (Fs r) c)
            ≤ α := by
  intro N
  induction N generalizing U with
  | zero =>
      intro hbudget
      have hnonneg := S.edgeMass_nonneg U
      norm_num at hbudget
      linarith
  | succ N ih =>
      intro hbudget
      by_cases hsmall : S.edgeMass U ≤ α
      · let Fdefault : V → Label := fun _ => Classical.choice (inferInstance : Nonempty Label)
        refine ⟨fun _ => Fdefault, ?_⟩
        have hmono :
            S.edgeMass
                (fun c =>
                  U c ∧ ∀ r : Fin (Nat.succ N), ¬ S.payloadSat ((fun _ => Fdefault) r) c)
              ≤ S.edgeMass U := by
          refine S.edgeMass_mono ?_
          intro c h
          exact h.1
        exact le_trans hmono hsmall
      · have hlarge : α < S.edgeMass U := lt_of_not_ge hsmall
        rcases hone ℓ U hlarge hacc with ⟨F, hF⟩
        let Urem : S.EdgeC → Prop := fun c => U c ∧ ¬ S.payloadSat F c
        have hsplit := S.edgeMass_split_payload U F
        have hrem_le : S.edgeMass Urem ≤ S.edgeMass U - β := by
          dsimp [Urem]
          nlinarith [hsplit, hF]
        have hsucc :
            ((Nat.succ N : ℕ) : ℝ) * β = (N : ℝ) * β + β := by
          norm_num [Nat.cast_add, Nat.cast_one, add_mul]
        have hbudget_tail : S.edgeMass Urem < (N : ℝ) * β := by
          nlinarith [hbudget, hsucc, hrem_le]
        have hacc_tail : ∀ c, Urem c → S.game.sat ℓ c := by
          intro c hc
          exact hacc c hc.1
        rcases ih Urem hacc_tail hbudget_tail with ⟨FsTail, htail⟩
        let Fs : Fin (Nat.succ N) → V → Label := fun r => Fin.cases F FsTail r
        refine ⟨Fs, ?_⟩
        have hmono :
            S.edgeMass
                (fun c => U c ∧ ∀ r : Fin (Nat.succ N), ¬ S.payloadSat (Fs r) c)
              ≤
            S.edgeMass
                (fun c => Urem c ∧ ∀ r : Fin N, ¬ S.payloadSat (FsTail r) c) := by
          refine S.edgeMass_mono ?_
          intro c hc
          constructor
          · constructor
            · exact hc.1
            · have hz := hc.2 0
              simpa [Fs] using hz
          · intro r
            have hr := hc.2 (Fin.succ r)
            simpa [Fs] using hr
        exact le_trans hmono htail

theorem acceptedPayloadListCover_of_oneStepAcceptedPayloadDecoder_with_length
    [Nonempty Label]
    (S : PayloadBundleUG H K)
    (hone : OneStepAcceptedPayloadDecoder S α β)
    {L : ℕ}
    (hLβ : 1 < (L : ℝ) * β) :
    AcceptedPayloadListCover S L α := by
  intro ℓ
  let U0 : S.EdgeC → Prop := fun c => S.game.sat ℓ c
  have hacc : ∀ c, U0 c → S.game.sat ℓ c := by
    intro c hc
    exact hc
  have hbudget : S.edgeMass U0 < (L : ℝ) * β := by
    exact lt_of_le_of_lt (S.edgeMass_le_one U0) hLβ
  rcases S.exists_payloadList_cover_of_oneStepAcceptedPayloadDecoder_aux
      hone ℓ U0 hacc L hbudget with ⟨Fs, hFs⟩
  refine ⟨Fs, ?_⟩
  rw [S.acceptedPayloadUncoveredMass_eq_edgeMass ℓ Fs]
  exact hFs

theorem acceptedPayloadListCover_of_oneStepAcceptedPayloadDecoder
    [Nonempty Label]
    (S : PayloadBundleUG H K)
    (hone : OneStepAcceptedPayloadDecoder S α β)
    (hβ : 0 < β) :
    AcceptedPayloadListCover S (Nat.ceil (1 / β) + 1) α := by
  refine S.acceptedPayloadListCover_of_oneStepAcceptedPayloadDecoder_with_length hone ?_
  have hceil : (1 / β : ℝ) ≤ (Nat.ceil (1 / β) : ℝ) := Nat.le_ceil (1 / β)
  have hsucc : (Nat.ceil (1 / β) : ℝ) < ((Nat.ceil (1 / β) + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.lt_succ_self (Nat.ceil (1 / β))
  have hmul : (1 / β : ℝ) * β = 1 := by
    field_simp [ne_of_gt hβ]
  nlinarith

end PayloadBundleUG

end

end UniqueGames.ConstantRegime
