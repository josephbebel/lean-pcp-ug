import UniqueGames.KMS.Outer.OneShot

/-!
# Comparing the points game with the repeated one-coordinate game

A strategy pair `(s₁, s₂)` for the Khot–Minzer–Safra (KMS) points game on `k` equations induces a
strategy `pointBaseRepeatedStrategy s₁ s₂` for the `k`-fold repetition of the one-coordinate game
`pointBaseGame`: each prover collects its `k` questions into one carrier and adds up the `k` local
advice lists. On a legitimate tuple the retained variable sets are disjoint, so the sum of the
local lists is the glued global list (`liftAdvice_gluePointAdvice_eq_sumLocalAdvice`) and the
induced strategy wins all coordinates exactly when the points verifier accepts. Writing `L` for
the probability that `k` iid uniform equations form a legitimate tuple, this gives
`pointsValue ≤ (winProb + (1 - L)) / L` (`pointsValue_le_repeatedGame_conditioned`) and its
consequences with the repeated value and Rao's parallel repetition bound.
-/

noncomputable section

namespace UniqueGames.KMS
open Games
namespace OuterPoints

open scoped BigOperators

open ConstantRegime
open DKKMS
open DKKMS.ThreeLin
open Boolean

universe u v

variable {ι : Type u} {E : Type v} [DecidableEq ι] [Fintype ι] [DecidableEq E]
  [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)]

omit [Fintype ι] [DecidableEq E] [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
theorem coordSpaceBiUnionEquiv_apply
    {U : Finset E} {W : E → Finset ι}
    (hW : (U : Set E).PairwiseDisjoint (fun e => (W e : Set ι)))
    (v : coordSpace (U.biUnion W)) (e : (U : Set E))
    (j : ι) (hj : j ∈ W e) :
    (coordSpaceBiUnionEquiv hW v e).1 j = v.1 j := by
  simp [coordSpaceBiUnionEquiv, coordSpaceEquiv, Equiv.arrowCongr, Equiv.piCurry,
    Set.biUnionEqSigmaOfDisjoint,
    Sigma.curry, Function.comp_apply, hj]
  congr 1

omit [Fintype ι] [DecidableEq E] [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
theorem liftAdvice_gluePointAdvice_apply
    {q : ℕ} {U : Finset E} {W : E → Finset ι}
    (hW : (U : Set E).PairwiseDisjoint (fun e => (W e : Set ι)))
    (xs : ∀ e : (U : Set E), PointAdvice ι q (W e))
    (r : Fin q) (e : (U : Set E)) (j : ι) (hj : j ∈ W e) :
    liftAdvice (gluePointAdvice hW xs) r j = liftAdvice (xs e) r j := by
  have hpoint :
      coordSpaceBiUnionEquiv hW (gluePointAdvice hW xs r) e = xs e r := by
    have h := congrFun
      (congrFun ((pointAdviceBiUnionEquiv hW).apply_symm_apply xs) e) r
    change coordSpaceBiUnionEquiv hW (gluePointAdvice hW xs r) e = xs e r at h
    exact h
  change (gluePointAdvice hW xs r).1 j = (xs e r).1 j
  calc
    (gluePointAdvice hW xs r).1 j =
        (coordSpaceBiUnionEquiv hW (gluePointAdvice hW xs r) e).1 j :=
      (coordSpaceBiUnionEquiv_apply hW (gluePointAdvice hW xs r) e j hj).symm
    _ = (xs e r).1 j := congrArg (fun z : coordSpace (W e) => z.1 j) hpoint

/-- The ambient advice list obtained by adding up per-equation point lists. -/
def sumLocalAdvice
    {q : ℕ} {U : Finset E} {W : E → Finset ι}
    (xs : ∀ e : (U : Set E), PointAdvice ι q (W e)) : Advice ι q :=
  fun r j => ∑ e : (U : Set E), liftAdvice (xs e) r j

omit [Fintype ι] [DecidableEq E] [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
theorem liftAdvice_gluePointAdvice_eq_sumLocalAdvice
    {q : ℕ} {U : Finset E} {W : E → Finset ι}
    (hW : (U : Set E).PairwiseDisjoint (fun e => (W e : Set ι)))
    (xs : ∀ e : (U : Set E), PointAdvice ι q (W e)) :
    liftAdvice (gluePointAdvice hW xs) = sumLocalAdvice xs := by
  funext r j
  change (gluePointAdvice hW xs r).1 j =
    ∑ e : (U : Set E), liftAdvice (xs e) r j
  by_cases hj : j ∈ U.biUnion W
  · rcases Finset.mem_biUnion.1 hj with ⟨e, heU, hje⟩
    let e' : (U : Set E) := ⟨e, heU⟩
    have hzero : ∀ (e'' : (U : Set E)), e'' ≠ e' →
        liftAdvice (xs e'') r j = 0 := by
      intro e'' hne
      have hnot : j ∉ W e''.1 := by
        intro hj''
        have hdis : Disjoint (W e''.1 : Set ι) (W e'.1 : Set ι) :=
          hW e''.2 e'.2 (fun heq => hne (Subtype.ext heq))
        exact Set.disjoint_left.1 hdis hj'' hje
      exact (mem_coordSpace.1 (liftAdvice_mem_coordSpace (xs e'') r) j hnot)
    calc
      (gluePointAdvice hW xs r).1 j = (xs e' r).1 j := by
        exact liftAdvice_gluePointAdvice_apply hW xs r e' j hje
      _ = liftAdvice (xs e') r j := rfl
      _ = ∑ e'' : (U : Set E), liftAdvice (xs e'') r j := by
        symm
        rw [Finset.sum_eq_single_of_mem e' (Finset.mem_univ _)]
        intro e'' _ hne
        exact hzero e'' hne
  · have hglobal : (gluePointAdvice hW xs r).1 j = 0 :=
      mem_coordSpace.1 (liftAdvice_mem_coordSpace (gluePointAdvice hW xs) r) j hj
    have hlocal : ∀ e : (U : Set E), liftAdvice (xs e) r j = 0 := by
      intro e
      apply mem_coordSpace.1 (liftAdvice_mem_coordSpace (xs e) r) j
      intro hje
      exact hj (Finset.mem_biUnion.2 ⟨e.1, e.2, hje⟩)
    rw [hglobal, Finset.sum_eq_zero]
    intro e he
    exact hlocal e

/-- The equation carrier seen by the points-game equation prover: the set of equations among `k`
questions of `pointBaseGame`. -/
def repeatedEquationCarrier
    {q k : ℕ} (xs : Fin k → PointBaseLeftQuestion ι E q) : Finset E :=
  Finset.univ.image (fun i => (xs i).1)

/-- The variable carrier seen by the points-game variable prover: the union of the variable sets
of `k` questions of `pointBaseGame`. -/
def repeatedVariableCarrier
    {q k : ℕ} (ys : Fin k → PointBaseRightQuestion ι q) : Finset ι :=
  Finset.univ.biUnion (fun i => (ys i).1)

/-- The sum of the advice lists of `k` equation-side questions of `pointBaseGame`. -/
def repeatedLeftAdvice
    {q k : ℕ} (xs : Fin k → PointBaseLeftQuestion ι E q) : Advice ι q :=
  fun r j => ∑ i : Fin k, (xs i).2 r j

/-- The sum of the advice lists of `k` variable-side questions of `pointBaseGame`. -/
def repeatedRightAdvice
    {q k : ℕ} (ys : Fin k → PointBaseRightQuestion ι q) : Advice ι q :=
  fun r j => ∑ i : Fin k, (ys i).2 r j

/-- The `k`-fold `pointBaseGame` strategy induced by a points-game strategy pair: each prover
answers every coordinate with its points-game answer on the collected carrier and the summed
advice list. -/
def pointBaseRepeatedStrategy
    {q k : ℕ}
    (s₁ : Finset E → Advice ι q → Space ι)
    (s₂ : Finset ι → Advice ι q → Space ι) :
    Strategy (Fin k → PointBaseLeftQuestion ι E q)
      (Fin k → PointBaseRightQuestion ι q)
      (Fin k → Space ι) (Fin k → Space ι) :=
  (fun xs _ => s₁ (repeatedEquationCarrier xs) (repeatedLeftAdvice xs),
    fun ys _ => s₂ (repeatedVariableCarrier ys) (repeatedRightAdvice ys))

open Boolean
omit [Fintype ι] [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
theorem repeatedEquationCarrier_localPointQuestion
    {inst : ThreeLin ι E} {q k : ℕ} {U : Finset E}
    (enum : (U : Set E) ≃ Fin k) (z : LocalPointPayload inst q U) :
    repeatedEquationCarrier (localPointQuestion (inst := inst) enum z).1 = U := by
  ext e
  constructor
  · intro he
    rcases Finset.mem_image.1 he with ⟨i, _, hi⟩
    have hmem : (enum.symm i).1 ∈ U := (enum.symm i).2
    have heq : (enum.symm i).1 = e := by
      simpa [localPointQuestion, enumPointBaseQuestion, pointBaseQuestion] using hi
    rwa [← heq]
  · intro he
    let e' : (U : Set E) := ⟨e, he⟩
    obtain ⟨i, hi⟩ := enum.symm.surjective e'
    apply Finset.mem_image.2
    refine ⟨i, Finset.mem_univ _, ?_⟩
    simpa [localPointQuestion, enumPointBaseQuestion, pointBaseQuestion, e'] using
      congrArg Subtype.val hi

open Boolean
omit [Fintype ι] [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
theorem repeatedVariableCarrier_localPointQuestion
    {inst : ThreeLin ι E} {q k : ℕ} {U : Finset E}
    (enum : (U : Set E) ≃ Fin k) (z : LocalPointPayload inst q U) :
    repeatedVariableCarrier (localPointQuestion (inst := inst) enum z).2 =
      pointVariables inst U z.1 := by
  ext j
  simp [repeatedVariableCarrier, pointVariables, restrictVars, localPointQuestion,
    enumPointBaseQuestion, pointBaseQuestion, enumPayloadEquiv, coordinatePayloadEquiv,
    localPayloadToCoordinate]
  constructor
  · rintro ⟨a, hja⟩
    refine ⟨(enum.symm a).1, (enum.symm a).2, ?_⟩
    simpa only [keptVars_single_eq (inst := inst) z.1 (enum.symm a).2] using hja
  · rintro ⟨e, heU, hje⟩
    let e' : (U : Set E) := ⟨e, heU⟩
    obtain ⟨a, ha⟩ := enum.symm.surjective e'
    refine ⟨a, ?_⟩
    rw [ha]
    rw [← keptVars_single_eq (inst := inst) z.1 e'.2]
    simpa [e'] using hje

open Boolean
omit [Fintype ι] [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
theorem localPointQuestion_advice_eq
    {inst : ThreeLin ι E} {q k : ℕ} {U : Finset E}
    (enum : (U : Set E) ≃ Fin k) (z : LocalPointPayload inst q U) (i : Fin k) :
    ((localPointQuestion (inst := inst) enum z).1 i).2 =
      liftAdvice (z.2 (enum.symm i)) := by
  change liftAdvice
      (cast (congrArg (PointAdvice ι q)
        (keptVars_single_eq (inst := inst) z.1 (enum.symm i).2))
        (z.2 (enum.symm i))) = liftAdvice (z.2 (enum.symm i))
  exact liftAdvice_cast_eq
    (h := keptVars_single_eq (inst := inst) z.1 (enum.symm i).2)
    (z.2 (enum.symm i))

open Boolean
omit [Fintype ι] [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
theorem repeatedLeftAdvice_localPointQuestion_eq_glued
    {inst : ThreeLin ι E} {q k : ℕ} {U : Finset E}
    (enum : (U : Set E) ≃ Fin k) (z : LocalPointPayload inst q U)
    (hW : (U : Set E).PairwiseDisjoint
      (fun e => (keptVars inst (toRestriction U z.1) e : Set ι))) :
    repeatedLeftAdvice (localPointQuestion (inst := inst) enum z).1 =
      liftAdvice (gluePointAdvice (W := fun e => keptVars inst (toRestriction U z.1) e)
        hW z.2) := by
  have hsum :
      repeatedLeftAdvice (localPointQuestion (inst := inst) enum z).1 =
        sumLocalAdvice z.2 := by
    funext r j
    unfold repeatedLeftAdvice sumLocalAdvice
    refine Fintype.sum_equiv enum.symm _ _ ?_
    intro i
    exact congrArg (fun a : Advice ι q => a r j)
      (localPointQuestion_advice_eq enum z i)
  rw [hsum]
  exact (liftAdvice_gluePointAdvice_eq_sumLocalAdvice (W := fun e =>
    keptVars inst (toRestriction U z.1) e) hW z.2).symm

open Boolean
omit [Fintype ι] [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
theorem repeatedRightAdvice_localPointQuestion_eq_glued
    {inst : ThreeLin ι E} {q k : ℕ} {U : Finset E}
    (enum : (U : Set E) ≃ Fin k) (z : LocalPointPayload inst q U)
    (hW : (U : Set E).PairwiseDisjoint
      (fun e => (keptVars inst (toRestriction U z.1) e : Set ι))) :
    repeatedRightAdvice (localPointQuestion (inst := inst) enum z).2 =
      liftAdvice (gluePointAdvice (W := fun e => keptVars inst (toRestriction U z.1) e)
        hW z.2) := by
  have hsame :
      repeatedRightAdvice (localPointQuestion (inst := inst) enum z).2 =
        repeatedLeftAdvice (localPointQuestion (inst := inst) enum z).1 := by
    funext r j
    simp [repeatedRightAdvice, repeatedLeftAdvice, localPointQuestion,
      enumPointBaseQuestion, pointBaseQuestion]
  rw [hsame]
  exact repeatedLeftAdvice_localPointQuestion_eq_glued enum z hW

open Boolean
omit [Module.Finite F2 (Space ι)] in
open Classical in
/-- On a legitimate tuple with a valid restriction, the induced repeated strategy wins every
coordinate of the corresponding question vector exactly when the points verifier accepts. -/
theorem pointBaseRepeated_accept_localPointQuestion_iff
    [Nonempty E] {inst : ThreeLin ι E} {β : ℝ} {q k : ℕ} {U : Finset E}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (enum : (U : Set E) ≃ Fin k)
    (hU : U ∈ legitTuples inst k)
    (z : LocalPointPayload inst q U)
    (hvalid : inst.ValidRestriction U (toRestriction U z.1))
    (s₁ : Finset E → Advice ι q → Space ι)
    (s₂ : Finset ι → Advice ι q → Space ι) :
    (∀ i : Fin k,
      (pointBaseGame inst β q hβ0 hβ1).accept
        ((localPointQuestion (inst := inst) enum z).1 i)
        ((localPointQuestion (inst := inst) enum z).2 i)
        ((pointBaseRepeatedStrategy s₁ s₂).1
          (localPointQuestion (inst := inst) enum z).1 i)
        ((pointBaseRepeatedStrategy s₁ s₂).2
          (localPointQuestion (inst := inst) enum z).2 i)) ↔
      pointsAccepts inst U (pointVariables inst U z.1)
        (s₁ U (liftAdvice (gluePointAdvice
          (W := fun e => keptVars inst (toRestriction U z.1) e)
          (keptVars_pairwiseDisjoint (legit_of_mem_legitTuples hU) hvalid) z.2)))
        (s₂ (pointVariables inst U z.1) (liftAdvice (gluePointAdvice
          (W := fun e => keptVars inst (toRestriction U z.1) e)
          (keptVars_pairwiseDisjoint (legit_of_mem_legitTuples hU) hvalid) z.2))) := by
  let x := localPointQuestion (inst := inst) enum z
  let hW := keptVars_pairwiseDisjoint (legit_of_mem_legitTuples hU) hvalid
  let a := s₁ U (liftAdvice (gluePointAdvice
    (W := fun e => keptVars inst (toRestriction U z.1) e) hW z.2))
  let b := s₂ (pointVariables inst U z.1) (liftAdvice (gluePointAdvice
    (W := fun e => keptVars inst (toRestriction U z.1) e) hW z.2))
  have hcarrier : repeatedEquationCarrier x.1 = U := by
    exact repeatedEquationCarrier_localPointQuestion enum z
  have hvcarrier : repeatedVariableCarrier x.2 = pointVariables inst U z.1 := by
    exact repeatedVariableCarrier_localPointQuestion enum z
  have hadviceLeft : repeatedLeftAdvice x.1 = liftAdvice (gluePointAdvice
      (W := fun e => keptVars inst (toRestriction U z.1) e) hW z.2) := by
    exact repeatedLeftAdvice_localPointQuestion_eq_glued enum z hW
  have hadviceRight : repeatedRightAdvice x.2 = liftAdvice (gluePointAdvice
      (W := fun e => keptVars inst (toRestriction U z.1) e) hW z.2) := by
    exact repeatedRightAdvice_localPointQuestion_eq_glued enum z hW
  have hfirst : (pointBaseRepeatedStrategy s₁ s₂).1 x.1 = fun _ => a := by
    funext i
    dsimp [pointBaseRepeatedStrategy, a]
    rw [hcarrier, hadviceLeft]
  have hsecond : (pointBaseRepeatedStrategy s₁ s₂).2 x.2 = fun _ => b := by
    funext i
    dsimp [pointBaseRepeatedStrategy, b]
    rw [hvcarrier, hadviceRight]
  change (∀ i : Fin k,
    (pointBaseGame inst β q hβ0 hβ1).accept (x.1 i) (x.2 i)
      ((pointBaseRepeatedStrategy s₁ s₂).1 x.1 i)
      ((pointBaseRepeatedStrategy s₁ s₂).2 x.2 i)) ↔ _
  rw [hfirst, hsecond]
  change (∀ i : Fin k,
    (∀ j ∈ (x.2 i).1, a j = b j) ∧ inst.Satisfies a (x.1 i).1) ↔ _
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro j hj
      rw [← hvcarrier] at hj
      rcases Finset.mem_biUnion.1 hj with ⟨i, _, hji⟩
      exact (h i).1 j hji
    · intro e he
      rw [← hcarrier] at he
      rcases Finset.mem_image.1 he with ⟨i, _, hi⟩
      rw [← hi]
      exact (h i).2
  · intro h i
    refine ⟨?_, ?_⟩
    · intro j hj
      exact h.1 j (by
        rw [← hvcarrier]
        exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hj⟩)
    · exact h.2 _ (by
        rw [← hcarrier]
        exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)

open Boolean
omit [Module.Finite F2 (Space ι)] in
open Classical in
/-- The value of a points-game strategy pair is at most `(w + (1 - L)) / L`, where `w` is the
winning probability of the induced strategy in the `k`-fold repetition of `pointBaseGame` and `L`
is the probability that `k` iid uniform equations form a legitimate tuple. -/
theorem pointsValue_le_repeatedGame_conditioned
    [Nonempty E] (inst : ThreeLin ι E) (β : ℝ) (q k : ℕ)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hlegit : (legitTuples inst k).Nonempty)
    (s₁ : Finset E → Advice ι q → Space ι)
    (s₂ : Finset ι → Advice ι q → Space ι) :
    pointsValue inst β q k s₁ s₂ ≤
      ((((pointBaseGame inst β q hβ0 hβ1).parallelRepeat k).winProb
          (pointBaseRepeatedStrategy s₁ s₂)) +
        (1 - (Probability.FDist.iid
          (Probability.FDist.uniform E) k).prob
            (fun es => Finset.univ.image es ∈ legitTuples inst k))) /
        (Probability.FDist.iid (Probability.FDist.uniform E) k).prob
          (fun es => Finset.univ.image es ∈ legitTuples inst k) := by
  let τ := pointBaseRepeatedStrategy (q := q) (k := k) s₁ s₂
  let P : EnumPointBaseQuestion ι E q k → Prop := fun qs =>
    ∀ i : Fin k,
      (pointBaseGame inst β q hβ0 hβ1).accept
        (qs.1 i) (qs.2 i) (τ.1 qs.1 i) (τ.2 qs.2 i)
  have hprob :
      (orderedPointSampleDist inst β q k hβ0 hβ1 hlegit).prob
          (fun z =>
            if hU : Finset.univ.image z.1 ∈ legitTuples inst k then
              if hweight :
                  restrictionWeight inst β (Finset.univ.image z.1) z.2.1 = 0 then False else
                let hvalid : inst.ValidRestriction
                    (Finset.univ.image z.1)
                    (toRestriction (Finset.univ.image z.1) z.2.1) :=
                  validRestriction_of_restrictionWeight_ne_zero hweight
                let V := pointVariables inst (Finset.univ.image z.1) z.2.1
                pointsAccepts inst (Finset.univ.image z.1) V
                  (s₁ (Finset.univ.image z.1) (liftAdvice (gluePointAdvice
                    (W := fun e => keptVars inst
                      (toRestriction (Finset.univ.image z.1) z.2.1) e)
                    (keptVars_pairwiseDisjoint (legit_of_mem_legitTuples hU) hvalid)
                    z.2.2)))
                  (s₂ V (liftAdvice (gluePointAdvice
                    (W := fun e => keptVars inst
                      (toRestriction (Finset.univ.image z.1) z.2.1) e)
                    (keptVars_pairwiseDisjoint (legit_of_mem_legitTuples hU) hvalid)
                    z.2.2)))
            else False) ≤
        (orderedPointSampleDist inst β q k hβ0 hβ1 hlegit).prob
          (fun z => P (orderedPointQuestion z)) := by
    apply (orderedPointSampleDist inst β q k hβ0 hβ1 hlegit).prob_mono
    intro z ha
    by_cases hU : Finset.univ.image z.1 ∈ legitTuples inst k
    · by_cases hweight :
          restrictionWeight inst β (Finset.univ.image z.1) z.2.1 = 0
      · simp [hU, hweight] at ha
      ·
        let hvalid : inst.ValidRestriction
            (Finset.univ.image z.1) (toRestriction (Finset.univ.image z.1) z.2.1) :=
          validRestriction_of_restrictionWeight_ne_zero hweight
        have hQ : pointsAccepts inst (Finset.univ.image z.1)
            (pointVariables inst (Finset.univ.image z.1) z.2.1)
            (s₁ (Finset.univ.image z.1) (liftAdvice (gluePointAdvice
              (W := fun e => keptVars inst
                (toRestriction (Finset.univ.image z.1) z.2.1) e)
              (keptVars_pairwiseDisjoint (legit_of_mem_legitTuples hU) hvalid)
              z.2.2)))
            (s₂ (pointVariables inst (Finset.univ.image z.1) z.2.1)
              (liftAdvice (gluePointAdvice
                (W := fun e => keptVars inst
                  (toRestriction (Finset.univ.image z.1) z.2.1) e)
                (keptVars_pairwiseDisjoint (legit_of_mem_legitTuples hU) hvalid)
                z.2.2))) := by
          simpa [hU, hweight] using ha
        have hacc :=
          (pointBaseRepeated_accept_localPointQuestion_iff hβ0 hβ1
            (orderedImageEnum z.1 hU) hU z.2 hvalid s₁ s₂).2 hQ
        simpa [P, τ, orderedPointQuestion, hU] using hacc
    · simp [hU] at ha
  have hwin :
      ((pointBaseGame inst β q hβ0 hβ1).parallelRepeat k).winProb τ =
        ((pointBaseGame inst β q hβ0 hβ1).parallelRepeat k).q.prob P := by
    unfold Games.Game.winProb
    apply Probability.FDist.prob_congr
    intro xy
    simp [P, Games.Game.wins]
  calc
    pointsValue inst β q k s₁ s₂ =
        (orderedPointSampleDist inst β q k hβ0 hβ1 hlegit).prob (fun z =>
          if hU : Finset.univ.image z.1 ∈ legitTuples inst k then
            if hweight :
                restrictionWeight inst β (Finset.univ.image z.1) z.2.1 = 0 then False else
              let hvalid : inst.ValidRestriction
                  (Finset.univ.image z.1)
                  (toRestriction (Finset.univ.image z.1) z.2.1) :=
                validRestriction_of_restrictionWeight_ne_zero hweight
              let V := pointVariables inst (Finset.univ.image z.1) z.2.1
              pointsAccepts inst (Finset.univ.image z.1) V
                (s₁ (Finset.univ.image z.1) (liftAdvice (gluePointAdvice
                  (W := fun e => keptVars inst
                    (toRestriction (Finset.univ.image z.1) z.2.1) e)
                  (keptVars_pairwiseDisjoint (legit_of_mem_legitTuples hU) hvalid)
                  z.2.2)))
                (s₂ V (liftAdvice (gluePointAdvice
                  (W := fun e => keptVars inst
                    (toRestriction (Finset.univ.image z.1) z.2.1) e)
                  (keptVars_pairwiseDisjoint (legit_of_mem_legitTuples hU) hvalid)
                  z.2.2)))
          else False) :=
      pointsValue_eq_orderedPointSampleDist_prob hβ0 hβ1 hlegit s₁ s₂
    _ ≤ (orderedPointSampleDist inst β q k hβ0 hβ1 hlegit).prob
        (fun z => P (orderedPointQuestion z)) := hprob
    _ ≤ ((((pointBaseGame inst β q hβ0 hβ1).parallelRepeat k).q.prob P) +
        (1 - (Probability.FDist.iid
          (Probability.FDist.uniform E) k).prob
            (fun es => Finset.univ.image es ∈ legitTuples inst k))) /
        (Probability.FDist.iid (Probability.FDist.uniform E) k).prob
          (fun es => Finset.univ.image es ∈ legitTuples inst k) :=
      orderedPointSampleDist_prob_orderedQuestion_le_baseGame_div_legit
        inst β q k hβ0 hβ1 hlegit P
    _ = ((((pointBaseGame inst β q hβ0 hβ1).parallelRepeat k).winProb τ) +
        (1 - (Probability.FDist.iid
          (Probability.FDist.uniform E) k).prob
            (fun es => Finset.univ.image es ∈ legitTuples inst k))) /
        (Probability.FDist.iid (Probability.FDist.uniform E) k).prob
          (fun es => Finset.univ.image es ∈ legitTuples inst k) := by
      rw [hwin]

open Boolean
omit [Module.Finite F2 (Space ι)] in
open Classical in
/-- `pointsValue_le_repeatedGame_conditioned` with the value of the `k`-fold repetition in place of
the winning probability of the induced strategy. -/
theorem pointsValue_le_repeatedGame_value_conditioned
    [Nonempty E] (inst : ThreeLin ι E) (β : ℝ) (q k : ℕ)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hlegit : (legitTuples inst k).Nonempty)
    (s₁ : Finset E → Advice ι q → Space ι)
    (s₂ : Finset ι → Advice ι q → Space ι) :
    pointsValue inst β q k s₁ s₂ ≤
      ((((pointBaseGame inst β q hβ0 hβ1).parallelRepeat k).value) +
        (1 - (Probability.FDist.iid
          (Probability.FDist.uniform E) k).prob
            (fun es => Finset.univ.image es ∈ legitTuples inst k))) /
        (Probability.FDist.iid (Probability.FDist.uniform E) k).prob
          (fun es => Finset.univ.image es ∈ legitTuples inst k) := by
  let μ : Probability.FDist (Fin k → E) :=
    Probability.FDist.iid (Probability.FDist.uniform E) k
  let L : (Fin k → E) → Prop := fun es =>
    Finset.univ.image es ∈ legitTuples inst k
  have hLnn : μ.probNNReal L ≠ 0 := by
    simpa [μ, L] using
      (iid_uniform_legitImage_probNNReal_ne_zero_of_nonempty
        (inst := inst) (k := k) hlegit)
  have hLpos : 0 < μ.prob L := by
    unfold Probability.FDist.prob
    exact_mod_cast (pos_iff_ne_zero.mpr hLnn)
  have hstrategy :=
    ((pointBaseGame inst β q hβ0 hβ1).parallelRepeat k).strategyValue_le_value
      (pointBaseRepeatedStrategy (q := q) (k := k) s₁ s₂)
  calc
    pointsValue inst β q k s₁ s₂ ≤
        ((((pointBaseGame inst β q hβ0 hβ1).parallelRepeat k).winProb
            (pointBaseRepeatedStrategy (q := q) (k := k) s₁ s₂)) +
          (1 - μ.prob L)) / μ.prob L := by
      simpa [μ, L] using
        (pointsValue_le_repeatedGame_conditioned inst β q k hβ0 hβ1 hlegit s₁ s₂)
    _ ≤ ((((pointBaseGame inst β q hβ0 hβ1).parallelRepeat k).value) +
          (1 - μ.prob L)) / μ.prob L := by
      apply div_le_div_of_nonneg_right
      · exact add_le_add hstrategy (le_refl _)
      · exact le_of_lt hLpos
    _ = ((((pointBaseGame inst β q hβ0 hβ1).parallelRepeat k).value) +
        (1 - (Probability.FDist.iid
          (Probability.FDist.uniform E) k).prob
            (fun es => Finset.univ.image es ∈ legitTuples inst k))) /
        (Probability.FDist.iid (Probability.FDist.uniform E) k).prob
          (fun es => Finset.univ.image es ∈ legitTuples inst k) := by
      rfl

open Games.Rao
omit [Module.Finite F2 (Space ι)] in
open Classical in
/-- If `pointBaseGame` has value at most `1 - ε`, the value of a points-game strategy pair is at
most `(exp (-(α * ε ^ 2 / 2) * k) + (1 - L)) / L`, with `α = raoTheorem4RealAlpha` from Rao's
parallel repetition theorem and `L` the legitimacy probability. -/
theorem pointsValue_le_repeatedGame_exp_conditioned
    [Nonempty E] (inst : ThreeLin ι E) (β : ℝ) (q k : ℕ)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hlegit : (legitTuples inst k).Nonempty) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hval : (pointBaseGame inst β q hβ0 hβ1).value ≤ 1 - ε)
    (s₁ : Finset E → Advice ι q → Space ι)
    (s₂ : Finset ι → Advice ι q → Space ι) :
    pointsValue inst β q k s₁ s₂ ≤
      ((Real.exp (-(raoTheorem4RealAlpha * ε ^ 2 / 2) * k)) +
        (1 - (Probability.FDist.iid
          (Probability.FDist.uniform E) k).prob
            (fun es => Finset.univ.image es ∈ legitTuples inst k))) /
        (Probability.FDist.iid (Probability.FDist.uniform E) k).prob
          (fun es => Finset.univ.image es ∈ legitTuples inst k) := by
  let μ : Probability.FDist (Fin k → E) :=
    Probability.FDist.iid (Probability.FDist.uniform E) k
  let L : (Fin k → E) → Prop := fun es =>
    Finset.univ.image es ∈ legitTuples inst k
  have hLnn : μ.probNNReal L ≠ 0 := by
    simpa [μ, L] using
      (iid_uniform_legitImage_probNNReal_ne_zero_of_nonempty
        (inst := inst) (k := k) hlegit)
  have hLpos : 0 < μ.prob L := by
    unfold Probability.FDist.prob
    exact_mod_cast (pos_iff_ne_zero.mpr hLnn)
  have hrepeat := pointBaseGame_parallelRepeat_value_le_exp
    inst β q hβ0 hβ1 hε0 hε1 hval k
  calc
    pointsValue inst β q k s₁ s₂ ≤
        ((((pointBaseGame inst β q hβ0 hβ1).parallelRepeat k).value) +
          (1 - μ.prob L)) / μ.prob L := by
      simpa [μ, L] using
        (pointsValue_le_repeatedGame_value_conditioned
          inst β q k hβ0 hβ1 hlegit s₁ s₂)
    _ ≤ (Real.exp (-(raoTheorem4RealAlpha * ε ^ 2 / 2) * k) +
          (1 - μ.prob L)) / μ.prob L := by
      apply div_le_div_of_nonneg_right
      · exact add_le_add hrepeat (le_refl _)
      · exact le_of_lt hLpos
    _ = ((Real.exp (-(raoTheorem4RealAlpha * ε ^ 2 / 2) * k)) +
        (1 - (Probability.FDist.iid
          (Probability.FDist.uniform E) k).prob
            (fun es => Finset.univ.image es ∈ legitTuples inst k))) /
        (Probability.FDist.iid (Probability.FDist.uniform E) k).prob
          (fun es => Finset.univ.image es ∈ legitTuples inst k) := by
      rfl
      

end OuterPoints
end UniqueGames.KMS
