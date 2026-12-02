import UniqueGames.KMS.Outer.Projection

/-!
# One-shot soundness for the point base game

At `k = 1` the Khot–Minzer–Safra (KMS) points-model outer verifier is the one-coordinate game
`pointBaseGame`: the legitimate one-equation tuples are exactly the singletons
(`legitTuples_one_eq_singleton_image`), and every strategy of `pointBaseGame` has the same winning
probability as the induced strategy pair in `pointsValue` with `k = 1`
(`pointBaseGame_winProb_eq_pointsValue_one`). With the rejection bound for the points game this
gives the one-shot value bound `pointBaseGame_value_le_one_sub_supported_rejection`.
-/

noncomputable section

namespace UniqueGames.KMS
open Games
namespace OuterPoints

open ConstantRegime
open DKKMS
open DKKMS.ThreeLin
open Boolean

universe u v

variable {ι : Type u} {E : Type v} [DecidableEq ι] [Fintype ι] [DecidableEq E]
  [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)]

omit [Fintype ι] [DecidableEq E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
theorem singleton_mem_legitTuples_one
    (inst : ThreeLin ι E) (e : E) :
    ({e} : Finset E) ∈ legitTuples inst 1 := by
  apply mem_legitTuples.2
  refine ⟨by simp, ?_, ?_⟩
  · simp [Legit]
  · simp [LegitB]

omit [Fintype ι] [DecidableEq E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
theorem mem_legitTuples_one_iff_singleton
    (inst : ThreeLin ι E) (U : Finset E) :
    U ∈ legitTuples inst 1 ↔ ∃ e, U = {e} := by
  constructor
  · intro hU
    obtain ⟨e, he⟩ := Finset.card_eq_one.mp (card_of_mem_legitTuples hU)
    exact ⟨e, he⟩
  · rintro ⟨e, rfl⟩
    exact singleton_mem_legitTuples_one inst e

omit [Fintype ι] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
theorem legitTuples_one_eq_singleton_image
    [Nonempty E] (inst : ThreeLin ι E) :
    legitTuples inst 1 =
      (Finset.univ : Finset E).image (fun e => ({e} : Finset E)) := by
  ext U
  constructor
  · intro hU
    obtain ⟨e, rfl⟩ := (mem_legitTuples_one_iff_singleton inst U).1 hU
    exact Finset.mem_image.2 ⟨e, Finset.mem_univ _, rfl⟩
  · intro hU
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hU
    exact singleton_mem_legitTuples_one inst e

/-- A restriction choice on the singleton tuple `{e}` is a single `Option ι`. -/
def singletonRestrictionTypeEquiv
    {ι E : Type*} [DecidableEq E] (e : E) :
    (∀ f ∈ ({e} : Finset E), Option ι) ≃ Option ι where
  toFun p := p e (by simp)
  invFun o := fun _ _ => o
  left_inv p := by
    funext f hf
    have hfe : f = e := Finset.mem_singleton.mp hf
    subst f
    rfl
  right_inv o := by
    rfl

theorem restrictionWeight_singleton_eq_stepWeight
    {ι E : Type*} [DecidableEq ι] [DecidableEq E]
    (inst : ThreeLin ι E) (β : ℝ) (e : E)
    (p : ∀ f ∈ ({e} : Finset E), Option ι) :
    restrictionWeight inst β {e} p = stepWeight inst β e (p e (by simp)) := by
  classical
  have hattach : ({e} : Finset E).attach = {⟨e, by simp⟩} := by
    ext f
    simp only [Finset.mem_attach, Finset.mem_singleton]
    constructor
    · intro _
      apply Subtype.ext
      exact Finset.mem_singleton.mp f.property
    · intro _
      subst f
      simp
  rw [restrictionWeight, hattach]
  simp

theorem pointVariables_singleton_eq
    {ι E : Type*} [DecidableEq ι] [DecidableEq E] (inst : ThreeLin ι E) (e : E)
    (p : ∀ f ∈ ({e} : Finset E), Option ι) :
    pointVariables inst {e} p =
      keptVars inst (singleRestriction e (p e (by simp))) e := by
  rw [pointVariables, restrictVars]
  ext i
  simp only [Finset.mem_biUnion]
  constructor
  · rintro ⟨f, hf, hif⟩
    have hfe : f = e := Finset.mem_singleton.mp hf
    have hkept := keptVars_single_eq (inst := inst) (U := {e}) p (e := e) (by simp)
    subst f
    rw [hkept] at hif
    exact hif
  · intro hi
    have hkept := keptVars_single_eq (inst := inst) (U := {e}) p (e := e) (by simp)
    exact ⟨e, Finset.mem_singleton_self e, hkept ▸ hi⟩

/-- On the singleton tuple `{e}`, a restriction choice together with a point list on the retained
variables is the same as a one-equation payload `SinglePointPayload inst q e`. -/
def singletonPointPayloadEquiv
    {ι E : Type*} [DecidableEq ι] [DecidableEq E]
    (inst : ThreeLin ι E) (q : ℕ) (e : E) :
    (Σ p : RestrictionType ({e} : Finset E),
      PointAdvice ι q (pointVariables inst {e} p)) ≃
      SinglePointPayload inst q e where
  toFun z :=
    ⟨z.1 e (by simp),
      cast (congrArg (PointAdvice ι q)
        (pointVariables_singleton_eq inst e z.1)) z.2⟩
  invFun z :=
    let p := (singletonRestrictionTypeEquiv e).symm z.1
    ⟨p,
      cast (congrArg (PointAdvice ι q)
        (pointVariables_singleton_eq inst e p).symm) z.2⟩
  left_inv z := by
    let h := pointVariables_singleton_eq inst e z.1
    apply Sigma.ext
    · exact (singletonRestrictionTypeEquiv e).symm_apply_apply z.1
    · apply heq_of_eq
      dsimp
      change cast (congrArg (PointAdvice ι q) h.symm)
          (cast (congrArg (PointAdvice ι q) h) z.2) = z.2
      exact pointAdvice_cast_roundtrip h.symm z.2
  right_inv z := by
    let p := (singletonRestrictionTypeEquiv e).symm z.1
    let h := pointVariables_singleton_eq inst e p
    apply Sigma.ext
    · exact (singletonRestrictionTypeEquiv e).apply_symm_apply z.1
    · apply heq_of_eq
      dsimp
      change cast (congrArg (PointAdvice ι q) h)
          (cast (congrArg (PointAdvice ι q) h.symm) z.2) = z.2
      exact pointAdvice_cast_roundtrip h z.2

theorem liftAdvice_cast_eq
    {ι : Type*} {q : ℕ} {A B : Finset ι} (h : A = B)
    (x : PointAdvice ι q A) :
    liftAdvice (cast (congrArg (PointAdvice ι q) h) x) = liftAdvice x := by
  cases h
  rfl

theorem singletonPointPayloadEquiv_symm_liftAdvice
    {ι E : Type*} [DecidableEq ι] [DecidableEq E]
    (inst : ThreeLin ι E) (q : ℕ) (e : E)
    (z : SinglePointPayload inst q e) :
    liftAdvice ((singletonPointPayloadEquiv inst q e).symm z).2 = liftAdvice z.2 := by
  rcases z with ⟨o, xs⟩
  dsimp [singletonPointPayloadEquiv, singletonRestrictionTypeEquiv]
  exact liftAdvice_cast_eq
    (h := (pointVariables_singleton_eq inst e (fun _ _ => o)).symm) xs

theorem singletonPointPayloadEquiv_symm_fst
    {ι E : Type*} [DecidableEq ι] [DecidableEq E]
    (inst : ThreeLin ι E) (q : ℕ) (e : E)
    (z : SinglePointPayload inst q e) :
    ((singletonPointPayloadEquiv inst q e).symm z).fst =
      (fun _ _ => z.fst) := by
  rcases z with ⟨o, xs⟩
  rfl

/-! ## Strategies on singleton carriers -/

/-- The equation-side strategy of the points game induced by a `pointBaseGame` strategy: on a
nonempty tuple `U` it answers as on a chosen equation of `U` (the unique one when `U` is a
singleton), and it answers `0` on the empty tuple. -/
noncomputable def pointBaseFirstStrategy
    {ι E : Type*} {q : ℕ}
    (σ : Strategy (PointBaseLeftQuestion ι E q) (PointBaseRightQuestion ι q)
      (Space ι) (Space ι))
    (U : Finset E) (x : Advice ι q) : Space ι :=
  if hU : U.Nonempty then σ.1 (Classical.choose hU, x) else 0

/-- The variable-side strategy of the points game induced by a `pointBaseGame` strategy; the
questions of the two games coincide on this side. -/
def pointBaseSecondStrategy
    {ι E : Type*} {q : ℕ}
    (σ : Strategy (PointBaseLeftQuestion ι E q) (PointBaseRightQuestion ι q)
      (Space ι) (Space ι))
    (V : Finset ι) (x : Advice ι q) : Space ι :=
  σ.2 (V, x)

theorem pointBaseFirstStrategy_singleton
    {ι E : Type*} {q : ℕ}
    (σ : Strategy (PointBaseLeftQuestion ι E q) (PointBaseRightQuestion ι q)
      (Space ι) (Space ι)) (e : E) (x : Advice ι q) :
    pointBaseFirstStrategy σ {e} x = σ.1 (e, x) := by
  classical
  unfold pointBaseFirstStrategy
  split
  · next hU =>
      have heq : Classical.choose hU = e :=
        Finset.mem_singleton.mp (Classical.choose_spec hU)
      rw [heq]
  · next hU =>
      exact (hU (by simp)).elim

theorem pointBaseSecondStrategy_apply
    {ι E : Type*} {q : ℕ}
    (σ : Strategy (PointBaseLeftQuestion ι E q) (PointBaseRightQuestion ι q)
      (Space ι) (Space ι)) (V : Finset ι) (x : Advice ι q) :
    pointBaseSecondStrategy σ V x = σ.2 (V, x) := by
  rfl

open Boolean Probability
omit [Module.Finite F2 (Space ι)] in
open Classical in
/-- `pointBaseGame` is the points game with `k = 1`: a strategy wins it with the same
probability as its induced strategy pair wins the points game. -/
theorem pointBaseGame_winProb_eq_pointsValue_one
    [Nonempty E] (inst : ThreeLin ι E) (β : ℝ) (q : ℕ)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (σ : Strategy (PointBaseLeftQuestion ι E q) (PointBaseRightQuestion ι q)
      (Space ι) (Space ι)) :
    (pointBaseGame inst β q hβ0 hβ1).winProb σ =
      pointsValue inst β q 1
        (pointBaseFirstStrategy σ) (pointBaseSecondStrategy σ) := by
  unfold Game.winProb
  rw [show (pointBaseGame inst β q hβ0 hβ1).q =
      pointBaseQuestionDist inst β q hβ0 hβ1 by rfl]
  rw [show pointBaseQuestionDist inst β q hβ0 hβ1 =
      (FDist.uniform E).bind (fun e =>
        (singlePointPayloadDist inst β q e hβ0 hβ1).map
          (pointBaseQuestion (inst := inst) q e)) by rfl]
  rw [FDist.prob_bind]
  simp only [FDist.prob_map_preimage]
  simp only [FDist.prob, FDist.probNNReal, FDist.uniform_apply]
  simp [singlePointPayloadDist]
  unfold pointsValue pointsExp
  rw [DKKMS.avgOn_eq_sum_inv,
    legitTuples_one_eq_singleton_image (inst := inst)]
  have hsingleton_inj :
      Set.InjOn (fun e : E => ({e} : Finset E))
        (↑(Finset.univ : Finset E) : Set E) := by
    intro a _ b _ hab
    have hamem : a ∈ ({b} : Finset E) := by
      have hsets : ({a} : Finset E) = {b} := hab
      rw [← hsets]
      simp
    exact Finset.mem_singleton.mp hamem
  rw [Finset.sum_image hsingleton_inj]
  rw [Finset.card_image_of_injOn hsingleton_inj]
  simp only [Finset.card_univ]
  apply Finset.sum_congr rfl
  intro e _
  congr 1
  have hrest : restrictionFinset inst ({e} : Finset E) = Finset.univ := by
    ext p
    simp [restrictionFinset]
  rw [hrest]
  unfold DKKMS.wexp adviceAvg Probability.avg
  simp_rw [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
  rw [← Fintype.sum_sigma (f := fun z :
      (Σ p : RestrictionType ({e} : Finset E),
        PointAdvice ι q (pointVariables inst {e} p)) =>
      restrictionWeight inst β {e} z.1 *
        ((if pointsAccepts inst {e} (pointVariables inst {e} z.1)
              (pointBaseFirstStrategy σ {e} (liftAdvice z.2))
              (pointBaseSecondStrategy σ (pointVariables inst {e} z.1)
                (liftAdvice z.2)) then (1 : ℝ) else 0) *
          (Fintype.card (PointAdvice ι q (pointVariables inst {e} z.1)) : ℝ)⁻¹))]
  apply Fintype.sum_equiv (singletonPointPayloadEquiv inst q e).symm
  intro z
  rcases z with ⟨o, xs⟩
  rw [singletonPointPayloadEquiv_symm_liftAdvice inst q e ⟨o, xs⟩]
  rw [singletonPointPayloadEquiv_symm_fst inst q e ⟨o, xs⟩]
  simp [pointBaseFirstStrategy_singleton, pointBaseSecondStrategy_apply]
  rw [pointVariables_singleton_eq inst e (fun _ _ => o)]
  have hiff :
      (pointBaseGame inst β q hβ0 hβ1).wins
          (pointBaseQuestion (inst := inst) q e ⟨o, xs⟩).1
          (pointBaseQuestion (inst := inst) q e ⟨o, xs⟩).2
          (σ.1 (pointBaseQuestion (inst := inst) q e ⟨o, xs⟩).1)
          (σ.2 (pointBaseQuestion (inst := inst) q e ⟨o, xs⟩).2) ↔
        pointsAccepts inst {e} (keptVars inst (singleRestriction e o) e)
          (σ.1 (e, liftAdvice xs))
          (σ.2 (keptVars inst (singleRestriction e o) e, liftAdvice xs)) := by
    simpa [Game.wins, pointBaseGame, pointBaseQuestion] using
      (pointBaseGame_accept_on_payload inst β q hβ0 hβ1 e ⟨o, xs⟩
        (σ.1 (pointBaseQuestion (inst := inst) q e ⟨o, xs⟩).1)
        (σ.2 (pointBaseQuestion (inst := inst) q e ⟨o, xs⟩).2))
  by_cases h :
      (pointBaseGame inst β q hβ0 hβ1).wins
        (pointBaseQuestion (inst := inst) q e ⟨o, xs⟩).1
        (pointBaseQuestion (inst := inst) q e ⟨o, xs⟩).2
        (σ.1 (pointBaseQuestion (inst := inst) q e ⟨o, xs⟩).1)
        (σ.2 (pointBaseQuestion (inst := inst) q e ⟨o, xs⟩).2)
  · have h' := hiff.mp h
    rw [ite_eq_left h, ite_eq_left h']
    simp [restrictionWeight_singleton_eq_stepWeight,
      Real.coe_toNNReal _ (stepWeight_nonneg hβ0 hβ1 e o)]
  · have h' := fun h' => h (hiff.mpr h')
    rw [ite_eq_right h, ite_eq_right h']
    norm_num

omit [Module.Finite F2 (Space ι)] in
open Classical in
/-- One-shot soundness: if the instance is regular, every assignment satisfies at most an
`s`-fraction of the equations with `s < 1`, and `482 ≤ (1 - s) * |E|`, then `pointBaseGame` has
value at most `1 - (β / 3) * (1 / 2 ^ q) * ((1 - s) / 2)`. -/
theorem pointBaseGame_value_le_one_sub_supported_rejection
    [Nonempty E] {s β : ℝ} (hs1 : s < 1) (h0 : 0 ≤ β) (h1 : β ≤ 1)
    (inst : ThreeLin ι E) (q : ℕ) (hreg : inst.IsRegular)
    (hsat : ∀ x : Space ι, inst.satFrac x ≤ s)
    (hsize : (482 : ℝ) * 1 ≤ (1 - s) * Fintype.card E) :
    (pointBaseGame inst β q h0 h1).value ≤
      1 - (β / 3) * ((1 : ℝ) / (2 : ℝ) ^ q) * ((1 - s) / 2) := by
  obtain ⟨e⟩ := (inferInstance : Nonempty E)
  have hne : (legitTuples inst 1).Nonempty :=
    ⟨{e}, singleton_mem_legitTuples_one inst e⟩
  apply (pointBaseGame inst β q h0 h1).value_le_of_forall_strategy
  intro σ
  rw [pointBaseGame_winProb_eq_pointsValue_one inst β q h0 h1 σ]
  apply pointsValue_le_one_sub_supported_rejection hs1 h0 h1 (by omega) hne hreg hsat
  simpa using hsize

end OuterPoints
end UniqueGames.KMS
