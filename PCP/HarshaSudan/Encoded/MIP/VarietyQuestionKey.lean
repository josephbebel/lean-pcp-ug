import PCP.HarshaSudan.Lemma4

/-!
# Keys of the variety question

The third question of the MIP verifier of Harsha–Sudan, *Small PCPs with low query complexity*
(§3.4) is the variety `𝒱_{S,α,x₁,…,x_k} = varietySA S E x α`. When `r > 0` and some point off the
grid exists, the pair `(x, α)` of node values and anchoring vector determines this variety and is
determined by it (`varietySA_parameter_key_injective`, `hsBoundedVariety_parameter_key_iff`). So two
random strings give the same third question exactly when they give the same pair `(x, α)`
(`hsMIPThirdQuestion_parameter_key_iff`), and the pair can serve as the proof address of that
question.
-/

namespace PCP.HarshaSudan
section

variable {F : Type*} [Field F] [DecidableEq F] {r m k : ℕ}

/-- For `r > 0` and a point `z ∈ (𝔽 ∖ S)^r`, the map `(x, α) ↦ varietySA S E x α` is injective:
`x` is recovered from the values at the nodes and `α` from the value at `z`. -/
theorem varietySA_parameter_key_injective (S : Finset F)
    (E : Fin k ↪ (Fin r → S)) (hr : 0 < r)
    (z : Fin r → F) (hz : ∀ i, z i ∉ S) :
    Function.Injective (fun p : (Fin k → Fin m → F) × (Fin m → F) =>
      varietySA S E p.1 p.2) := by
  intro p q hpq
  have hx : p.1 = q.1 := by
    funext j
    have h := congrArg (fun V : Variety F r m => V.evalAt (node E j)) hpq
    rw [varietySA_evalAt_node S E p.1 p.2 j hr,
      varietySA_evalAt_node S E q.1 q.2 j hr] at h
    exact h
  have ha : p.2 = q.2 := by
    funext i
    have h := congrArg (fun V : Variety F r m => V.evalAt z i) hpq
    rw [varietySA_evalAt, varietySA_evalAt, hx] at h
    exact mul_right_cancel₀ (eval_zS_ne_zero hz) (add_left_cancel h)
  exact Prod.ext hx ha

end
end PCP.HarshaSudan

namespace PCP.HarshaSudan
section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
  {r m k : ℕ}

theorem hsBoundedVariety_parameter_key_injective (S : Finset F)
    (E : Fin k ↪ (Fin r → S)) (hr : 0 < r)
    (z : Fin r → F) (hz : ∀ i, z i ∉ S) :
    Function.Injective (fun p : (Fin k → Fin m → F) × (Fin m → F) =>
      HSQuestion.toBounded S.card
        (Sum.inr (Sum.inr (varietySA S E p.1 p.2)))) := by
  intro p q hpq
  have hproper (v : (Fin k → Fin m → F) × (Fin m → F)) :
      (HSQuestion.toBounded S.card
        (Sum.inr (Sum.inr (varietySA S E v.1 v.2)))).toHSQuestion =
      Sum.inr (Sum.inr (varietySA S E v.1 v.2)) := by
    simp only [HSQuestion.toBounded, HSBoundedQuestion.toHSQuestion,
      Sum.map_inr]
    congr 2
    funext i
    have hi := varietySA_degreeLE S E v.1 v.2 i
    simp [hi]
  have hv := congrArg HSBoundedQuestion.toHSQuestion hpq
  rw [hproper, hproper] at hv
  simp only [Sum.inr.injEq] at hv
  exact varietySA_parameter_key_injective S E hr z hz hv

theorem hsBoundedVariety_parameter_key_iff (S : Finset F)
    (E : Fin k ↪ (Fin r → S)) (hr : 0 < r)
    (z : Fin r → F) (hz : ∀ i, z i ∉ S)
    (p q : (Fin k → Fin m → F) × (Fin m → F)) :
    HSQuestion.toBounded S.card
      (Sum.inr (Sum.inr (varietySA S E p.1 p.2))) =
      HSQuestion.toBounded S.card
        (Sum.inr (Sum.inr (varietySA S E q.1 q.2))) ↔
      p = q := by
  constructor
  · intro h
    exact hsBoundedVariety_parameter_key_injective S E hr z hz h
  · intro h
    rw [h]

/-- For `r > 0`, the varieties asked as third question on random strings `ω₁`, `ω₂` are equal
exactly when the selected node values `I.x (jSel.index …)` and the anchoring vectors `alphaOf …`
agree. -/
theorem hsMIPThirdQuestion_parameter_key_iff
    (I : GapPCSInstance F m k s t) (S : Finset F)
    (E : Fin k ↪ (Fin r → S)) (jSel : UniformConstraintSelector F m t)
    (hr : 0 < r) (ω₁ ω₂ : MIPRand F m r S) :
    HSQuestion.toBounded S.card
      (Sum.inr (Sum.inr (mipVariety I S E jSel ω₁))) =
      HSQuestion.toBounded S.card
        (Sum.inr (Sum.inr (mipVariety I S E jSel ω₂))) ↔
      (I.x (jSel.index ω₁.1.1.2.1),
        alphaOf S E (I.x (jSel.index ω₁.1.1.2.1))
          (ω₁.2 : Fin r → F) (mipPoint ω₁)) =
      (I.x (jSel.index ω₂.1.1.2.1),
        alphaOf S E (I.x (jSel.index ω₂.1.1.2.1))
          (ω₂.2 : Fin r → F) (mipPoint ω₂)) := by
  let p : (Fin k → Fin m → F) × (Fin m → F) :=
    (I.x (jSel.index ω₁.1.1.2.1),
      alphaOf S E (I.x (jSel.index ω₁.1.1.2.1)) ω₁.2 (mipPoint ω₁))
  let q : (Fin k → Fin m → F) × (Fin m → F) :=
    (I.x (jSel.index ω₂.1.1.2.1),
      alphaOf S E (I.x (jSel.index ω₂.1.1.2.1)) ω₂.2 (mipPoint ω₂))
  change HSQuestion.toBounded S.card
      (Sum.inr (Sum.inr (varietySA S E p.1 p.2))) =
    HSQuestion.toBounded S.card
      (Sum.inr (Sum.inr (varietySA S E q.1 q.2))) ↔ p = q
  exact hsBoundedVariety_parameter_key_iff S E hr ω₁.2 ω₁.2.2 p q

end
end PCP.HarshaSudan
