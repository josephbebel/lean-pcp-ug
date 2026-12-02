import Probability.FDist.Information.ConditionalMutualInfo
import Probability.FDist.Information.PublicFiberTransfer

/-!
# Conditioning on a fixed event in two ways

Suppose the event `{Cvar = c ∧ E (Zvar)}` coincides with `{W ∧ Fine = d}`. Then conditioning the
law of `Zvar` first on `Cvar = c` and then on `E` gives the same distribution as conditioning the
source on `W` and then taking the law of `Zvar` given `Fine = d`
(`condFst_cond_event_eq_condLawGiven_cond_of_fixedEvent_iff`). The file also proves the
accompanying positivity facts. These identities are used in the formalization of Rao,
*Parallel Repetition in Projection Games and a Concentration Bound*.
-/

namespace Probability

noncomputable section

namespace FDist

variable {Ω C Z : Type*} [Fintype Ω] [Fintype C] [Fintype Z]

/-- Mass of a pushforward after conditioning on a positive event. -/
theorem cond_map_apply_event
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (μ : FDist α) (E : α → Prop) [DecidablePred E]
    (hE : μ.probNNReal E ≠ 0) (f : α → β) (b : β) :
    ((μ.cond E hE).map f).p b =
      μ.probNNReal (fun a => E a ∧ f a = b) / μ.probNNReal E := by
  classical
  rw [FDist.map_apply]
  unfold FDist.probNNReal
  calc
    (∑ a : α, if f a = b then (μ.cond E hE).p a else 0)
        =
      (∑ a : α, if E a ∧ f a = b then μ.p a / μ.probNNReal E else 0) := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        by_cases hEa : E a
        · by_cases hfb : f a = b
          · simp [hEa, hfb, FDist.cond_apply_of_mem]
          · simp [hEa, hfb]
        · simp [hEa, FDist.cond_apply_of_not_mem]
    _ =
      (∑ a : α, if E a ∧ f a = b then μ.p a else 0) / μ.probNNReal E := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl ?_
        intro a _ha
        by_cases h : E a ∧ f a = b <;> simp [h]

/-- A positive subevent forces every containing event to have positive mass. -/
theorem probNNReal_ne_zero_of_mono_event
    {α : Type*} [Fintype α]
    (μ : FDist α)
    (E F : α → Prop) [DecidablePred E] [DecidablePred F]
    (hEF : ∀ a, E a → F a)
    (hE : μ.probNNReal E ≠ 0) :
    μ.probNNReal F ≠ 0 := by
  intro hF
  have hle : μ.probNNReal E ≤ μ.probNNReal F := μ.probNNReal_mono hEF
  have hE0 : μ.probNNReal E = 0 := by
    exact le_antisymm (by simpa [hF] using hle) (zero_le)
  exact hE hE0

/-- If `{Cvar = c ∧ E (Zvar)} = {W ∧ Fine = d}` and `Fine = d` has positive probability under
`μ` conditioned on `W`, then `E` has positive probability under the law of `Zvar` given
`Cvar = c`. -/
theorem condFst_event_ne_zero_of_cond_map_ne_zero_of_fixedEvent_iff
    {D : Type*} [Fintype D]
    [DecidableEq C] [DecidableEq D] [Nonempty Z]
    (μ : FDist Ω) (W : Ω → Prop) [DecidablePred W]
    (Cvar : Ω → C) (Fine : Ω → D) (Zvar : Ω → Z)
    (c : C) (d : D) (E : Z → Prop) [DecidablePred E]
    (hW : μ.probNNReal W ≠ 0)
    (hd : ((μ.cond W hW).map Fine).p d ≠ 0)
    (hiff : ∀ ω, Cvar ω = c ∧ E (Zvar ω) ↔ W ω ∧ Fine ω = d) :
    (((μ.map fun ω => (Cvar ω, Zvar ω)).condFst c).probNNReal E) ≠ 0 := by
  classical
  let J : FDist (C × Z) := μ.map fun ω => (Cvar ω, Zvar ω)
  have hJfst : J.map Prod.fst = μ.map Cvar := by
    dsimp [J]
    rw [FDist.map_map]
  have hwfine : μ.probNNReal (fun ω => W ω ∧ Fine ω = d) ≠ 0 := by
    intro hzero
    apply hd
    rw [FDist.cond_map_apply_event μ W hW Fine d]
    simp [hzero]
  have hpublic :
      μ.probNNReal (fun ω => Cvar ω = c ∧ E (Zvar ω)) ≠ 0 := by
    rw [μ.probNNReal_congr hiff]
    exact hwfine
  have hc : (μ.map Cvar).p c ≠ 0 := by
    rw [FDist.map_apply]
    exact FDist.probNNReal_ne_zero_of_mono_event μ
      (fun ω => Cvar ω = c ∧ E (Zvar ω))
      (fun ω => Cvar ω = c)
      (fun ω hω => hω.1)
      hpublic
  have hJc : (J.map Prod.fst).p c ≠ 0 := by
    rw [hJfst]
    exact hc
  rw [FDist.condFst_probNNReal_eq_div_of_marginal_ne_zero J c E hJc]
  rw [hJfst]
  have hJevent :
      J.probNNReal (fun z : C × Z => z.1 = c ∧ E z.2) =
        μ.probNNReal (fun ω => Cvar ω = c ∧ E (Zvar ω)) := by
    dsimp [J]
    rw [FDist.probNNReal_map_preimage]
  rw [hJevent]
  exact div_ne_zero hpublic hc

/-- If `{Cvar = c ∧ E (Zvar)} = {W ∧ Fine = d}` and the relevant events have positive
probability, then the law of `Zvar` given `Cvar = c`, conditioned on `E`, equals the law of
`Zvar` given `Fine = d` under `μ` conditioned on `W`. -/
theorem condFst_cond_event_eq_condLawGiven_cond_of_fixedEvent_iff
    {D : Type*} [Fintype D]
    [DecidableEq C] [DecidableEq D] [DecidableEq Z] [Nonempty Z]
    (μ : FDist Ω) (W : Ω → Prop) [DecidablePred W]
    (Cvar : Ω → C) (Fine : Ω → D) (Zvar : Ω → Z)
    (c : C) (d : D) (E : Z → Prop) [DecidablePred E]
    (hW : μ.probNNReal W ≠ 0)
    (hc : (μ.map Cvar).p c ≠ 0)
    (hE : (((μ.map fun ω => (Cvar ω, Zvar ω)).condFst c).probNNReal E) ≠ 0)
    (hd : ((μ.cond W hW).map Fine).p d ≠ 0)
    (hiff : ∀ ω, Cvar ω = c ∧ E (Zvar ω) ↔ W ω ∧ Fine ω = d) :
    (((μ.map fun ω => (Cvar ω, Zvar ω)).condFst c).cond E hE) =
      FDist.condLawGiven (μ.cond W hW) Fine Zvar d := by
  classical
  let J : FDist (C × Z) := μ.map fun ω => (Cvar ω, Zvar ω)
  let K : FDist (D × Z) := (μ.cond W hW).map fun ω => (Fine ω, Zvar ω)
  have hJfst : J.map Prod.fst = μ.map Cvar := by
    dsimp [J]
    rw [FDist.map_map]
  have hKfst : K.map Prod.fst = (μ.cond W hW).map Fine := by
    dsimp [K]
    rw [FDist.map_map]
  have hJc : (J.map Prod.fst).p c ≠ 0 := by
    rw [hJfst]
    exact hc
  have hKd : (K.map Prod.fst).p d ≠ 0 := by
    rw [hKfst]
    exact hd
  have hpublic_event :
      μ.probNNReal (fun ω => Cvar ω = c ∧ E (Zvar ω)) =
        μ.probNNReal (fun ω => W ω ∧ Fine ω = d) := by
    exact μ.probNNReal_congr hiff
  have hfiber_event :
      (J.condFst c).probNNReal E =
        μ.probNNReal (fun ω => W ω ∧ Fine ω = d) / (μ.map Cvar).p c := by
    rw [FDist.condFst_probNNReal_eq_div_of_marginal_ne_zero J c E hJc]
    rw [hJfst]
    have hJevent :
        J.probNNReal (fun z : C × Z => z.1 = c ∧ E z.2) =
          μ.probNNReal (fun ω => Cvar ω = c ∧ E (Zvar ω)) := by
      dsimp [J]
      rw [FDist.probNNReal_map_preimage]
    rw [hJevent, hpublic_event]
  have hcancel :
      ∀ {a b m : NNReal}, m ≠ 0 → (a / m) / (b / m) = a / b := by
    intro a b m hm
    field_simp [hm]
  apply FDist.ext
  intro z
  unfold FDist.condLawGiven
  change (((J.condFst c).cond E hE).p z) = (K.condFst d).p z
  by_cases hzE : E z
  · rw [FDist.cond_apply_of_mem _ E hE hzE]
    rw [FDist.condFst_apply_of_marginal_ne_zero J c hJc z]
    rw [FDist.condFst_apply_of_marginal_ne_zero K d hKd z]
    have hKden :
        (K.map Prod.fst).p d =
          μ.probNNReal (fun ω => W ω ∧ Fine ω = d) / μ.probNNReal W := by
      rw [hKfst]
      exact FDist.cond_map_apply_event μ W hW Fine d
    have hKnum :
        K.p (d, z) = J.p (c, z) / μ.probNNReal W := by
      dsimp [K, J]
      rw [FDist.cond_map_apply_event μ W hW (fun ω => (Fine ω, Zvar ω)) (d, z)]
      rw [FDist.map_apply]
      congr 1
      apply μ.probNNReal_congr
      intro ω
      constructor
      · intro hω
        rcases hω with ⟨hWω, hpair⟩
        have hfine : Fine ω = d := (Prod.ext_iff.mp hpair).1
        have hz : Zvar ω = z := (Prod.ext_iff.mp hpair).2
        have hpub := (hiff ω).mpr ⟨hWω, hfine⟩
        exact Prod.ext hpub.1 hz
      · intro hω
        have hcω : Cvar ω = c := (Prod.ext_iff.mp hω).1
        have hz : Zvar ω = z := (Prod.ext_iff.mp hω).2
        have hWfine := (hiff ω).mp ⟨hcω, by simpa [hz] using hzE⟩
        exact ⟨hWfine.1, Prod.ext hWfine.2 hz⟩
    rw [hfiber_event, hKden, hKnum]
    rw [hJfst]
    rw [hcancel hc, hcancel hW]
  · rw [FDist.cond_apply_of_not_mem _ E hE hzE]
    rw [FDist.condFst_apply_of_marginal_ne_zero K d hKd z]
    have hKnum_zero : K.p (d, z) = 0 := by
      dsimp [K]
      rw [FDist.cond_map_apply_event μ W hW (fun ω => (Fine ω, Zvar ω)) (d, z)]
      have hzero :
          μ.probNNReal (fun ω => W ω ∧ (Fine ω, Zvar ω) = (d, z)) = 0 := by
        unfold FDist.probNNReal
        rw [Finset.sum_eq_zero]
        intro ω _hω
        by_cases hωevent : W ω ∧ (Fine ω, Zvar ω) = (d, z)
        · rcases hωevent with ⟨hWω, hpair⟩
          have hfine : Fine ω = d := (Prod.ext_iff.mp hpair).1
          have hz : Zvar ω = z := (Prod.ext_iff.mp hpair).2
          have hpub := (hiff ω).mpr ⟨hWω, hfine⟩
          exact False.elim (hzE (by simpa [hz] using hpub.2))
        · by_cases hWω : W ω
          · by_cases hfine : Fine ω = d
            · by_cases hz : Zvar ω = z
              · exact False.elim (hωevent ⟨hWω, Prod.ext hfine hz⟩)
              · simp [hWω, hfine, hz]
            · simp [hWω, hfine]
          · simp [hWω]
      rw [hzero]
      simp
    rw [hKnum_zero]
    simp

variable {F : Type*} [Fintype F]

/-- If `Fine = f` has positive probability and `b` has positive mass under the law of `Base` given
`Fine = f`, then `(f, b)` has positive mass under the joint law of `(Fine, Base)`. -/
theorem pair_map_ne_zero_of_condLawGiven_ne_zero_event
    {B : Type*} [Fintype B] [DecidableEq F] [DecidableEq B]
    [Nonempty B]
    (μ : FDist Ω) (Fine : Ω → F) (Base : Ω → B)
    (f : F) (b : B)
    (hf : (μ.map Fine).p f ≠ 0)
    (hb : (FDist.condLawGiven μ Fine Base f).p b ≠ 0) :
    (μ.map fun ω => (Fine ω, Base ω)).p (f, b) ≠ 0 := by
  classical
  let M : FDist (F × B) := μ.map fun ω => (Fine ω, Base ω)
  have hMfst : M.map Prod.fst = μ.map Fine := by
    dsimp [M]
    rw [FDist.map_map]
  have hMf : (M.map Prod.fst).p f ≠ 0 := by
    rw [hMfst]
    exact hf
  intro hzero
  apply hb
  unfold FDist.condLawGiven
  rw [FDist.condFst_apply_of_marginal_ne_zero M f hMf b]
  rw [hzero]
  simp

/-- If `Fine = f` has positive probability and `(f, b)` has positive mass under the joint law of
`(Fine, Base)`, then `b` has positive mass under the law of `Base` given `Fine = f`. -/
theorem condLawGiven_ne_zero_of_pair_map_ne_zero_event
    {B : Type*} [Fintype B] [DecidableEq F] [DecidableEq B]
    [Nonempty B]
    (μ : FDist Ω) (Fine : Ω → F) (Base : Ω → B)
    (f : F) (b : B)
    (hf : (μ.map Fine).p f ≠ 0)
    (hpair : (μ.map fun ω => (Fine ω, Base ω)).p (f, b) ≠ 0) :
    (FDist.condLawGiven μ Fine Base f).p b ≠ 0 := by
  classical
  let M : FDist (F × B) := μ.map fun ω => (Fine ω, Base ω)
  have hMfst : M.map Prod.fst = μ.map Fine := by
    dsimp [M]
    rw [FDist.map_map]
  have hMf : (M.map Prod.fst).p f ≠ 0 := by
    rw [hMfst]
    exact hf
  unfold FDist.condLawGiven
  rw [FDist.condFst_apply_of_marginal_ne_zero M f hMf b]
  exact div_ne_zero hpair hMf

end FDist

end

end Probability
