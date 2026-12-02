import UniqueGames.ConstantRegime.CompressedQary.AffineProjection.OuterReduction
import Mathlib.Algebra.BigOperators.Fin
import Probability.Average.Lemmas

/-!
# UniqueGames.ConstantRegime.CompressedQary.AffineProjection.Max3LIN

The base affine projection-game construction from Max-3LIN over `F₂`.

Each equation `x₀ + x₁ + x₂ = rhs` becomes a left vertex.  The left label is a pair
`(x₀, x₁)`, and the third variable is recovered as `x₀ + x₁ + rhs`.  The three incident edge
constraints are therefore surjective affine projections `F₂² → F₂`.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

/-- A finite Max-3LIN instance over `F₂`. -/
structure Max3LINInstance where
  Var : Type*
  Eq : Type*
  varFintype : Fintype Var
  eqFintype : Fintype Eq
  varDecEq : DecidableEq Var
  x0 : Eq → Var
  x1 : Eq → Var
  x2 : Eq → Var
  rhs : Eq → ZMod 2

attribute [instance] Max3LINInstance.varFintype Max3LINInstance.eqFintype
attribute [instance] Max3LINInstance.varDecEq

namespace Max3LINInstance

/-- A Max-3LIN assignment. -/
abbrev Assignment (I : Max3LINInstance) :=
  I.Var → ZMod 2

/-- Left-hand side of one Max-3LIN equation. -/
def lhs (I : Max3LINInstance) (σ : I.Assignment) (e : I.Eq) : ZMod 2 :=
  σ (I.x0 e) + σ (I.x1 e) + σ (I.x2 e)

/-- Satisfaction predicate for one Max-3LIN equation. -/
def Satisfied (I : Max3LINInstance) (σ : I.Assignment) (e : I.Eq) : Prop :=
  I.lhs σ e = I.rhs e

/-- Equation-satisfaction indicator. -/
def equationSatisfiedIndicator (I : Max3LINInstance) (σ : I.Assignment) (e : I.Eq) : ℝ := by
  classical
  exact if I.Satisfied σ e then 1 else 0

/-- Uniform value of a Max-3LIN assignment. -/
def value (I : Max3LINInstance) (σ : I.Assignment) : ℝ :=
  Probability.avg fun e : I.Eq => I.equationSatisfiedIndicator σ e

/-- Bounded occurrence predicate for variables. -/
def OccurrenceBound (I : Max3LINInstance) (Δ : ℕ) : Prop :=
  ∀ x : I.Var,
    (Finset.univ.filter fun e : I.Eq =>
      I.x0 e = x ∨ I.x1 e = x ∨ I.x2 e = x).card ≤ Δ

/-- The first coordinate projection `F₂² → F₂`. -/
def firstProj : AffineSurjMap 2 2 1 where
  toMap :=
    { lin := fun _ i => if i = 0 then 1 else 0
      shift := fun _ => 0 }
  surjective := by
    intro y
    refine ⟨fun i => if i = 0 then y 0 else 0, ?_⟩
    ext j
    fin_cases j
    simp [AffineMapData.eval]

@[simp]
theorem firstProj_eval (x : AffineLabelSpace 2 2) :
    firstProj.eval x = fun _ => x 0 := by
  ext j
  fin_cases j
  norm_num [firstProj, AffineSurjMap.eval, AffineMapData.eval, Fin.sum_univ_two]

/-- The second coordinate projection `F₂² → F₂`. -/
def secondProj : AffineSurjMap 2 2 1 where
  toMap :=
    { lin := fun _ i => if i = 1 then 1 else 0
      shift := fun _ => 0 }
  surjective := by
    intro y
    refine ⟨fun i => if i = 1 then y 0 else 0, ?_⟩
    ext j
    fin_cases j
    simp [AffineMapData.eval]

@[simp]
theorem secondProj_eval (x : AffineLabelSpace 2 2) :
    secondProj.eval x = fun _ => x 1 := by
  ext j
  fin_cases j
  norm_num [secondProj, AffineSurjMap.eval, AffineMapData.eval, Fin.sum_univ_two]

/-- The affine projection recovering the third variable from `(x₀,x₁)` and the equation RHS. -/
def thirdProj (rhs : ZMod 2) : AffineSurjMap 2 2 1 where
  toMap :=
    { lin := fun _ _ => 1
      shift := fun _ => rhs }
  surjective := by
    intro y
    refine ⟨fun i => if i = 0 then y 0 - rhs else 0, ?_⟩
    ext j
    fin_cases j
    simp [AffineMapData.eval]

@[simp]
theorem thirdProj_eval (rhs : ZMod 2) (x : AffineLabelSpace 2 2) :
    (thirdProj rhs).eval x = fun _ => x 0 + x 1 + rhs := by
  ext j
  fin_cases j
  simp [thirdProj, AffineSurjMap.eval, AffineMapData.eval]

/-- The variable touched by the `t`-th incidence of an equation. -/
def edgeVar (I : Max3LINInstance) (e : I.Eq) : Fin 3 → I.Var
  | ⟨0, _⟩ => I.x0 e
  | ⟨1, _⟩ => I.x1 e
  | ⟨2, _⟩ => I.x2 e

/-- The affine projection attached to the `t`-th incidence of an equation. -/
def edgeProj (I : Max3LINInstance) (e : I.Eq) : Fin 3 → AffineSurjMap 2 2 1
  | ⟨0, _⟩ => firstProj
  | ⟨1, _⟩ => secondProj
  | ⟨2, _⟩ => thirdProj (I.rhs e)

/-- The affine projection outer instance associated to Max-3LIN. -/
@[reducible] def toAffineProjectionOuter (I : Max3LINInstance) : AffineProjectionOuter 2 3 where
  U := I.Eq
  V := I.Var
  uFintype := inferInstance
  vFintype := inferInstance
  a := 2
  b := 1
  edgeVertex := I.edgeVar
  proj := I.edgeProj

/-- Local left label induced by a global Max-3LIN assignment. -/
def localLabelOfAssignment (I : Max3LINInstance) (σ : I.Assignment) (e : I.Eq) :
    AffineLabelSpace 2 2 :=
  fun i => if i = 0 then σ (I.x0 e) else σ (I.x1 e)

/-- Right label induced by a global Max-3LIN assignment. -/
def rightLabelOfAssignment (I : Max3LINInstance) (σ : I.Assignment) (v : I.Var) :
    AffineLabelSpace 2 1 :=
  fun _ => σ v

/-- The Max-3LIN assignment read from right labels of the affine projection instance. -/
def rightAssignmentOfLabeling (I : Max3LINInstance)
    (labV : (I.toAffineProjectionOuter).RightLabeling) : I.Assignment :=
  fun v => labV v (0 : Fin 1)

/--
If a Max-3LIN assignment satisfies an equation, then the induced affine projection labels satisfy
all three incident projection edges.
-/
theorem edgeSatisfied_of_satisfied (I : Max3LINInstance) (σ : I.Assignment)
    {e : I.Eq} (h : I.Satisfied σ e) (k : Fin 3) :
    (I.toAffineProjectionOuter).edgeSatisfied
      (I.localLabelOfAssignment σ) (I.rightLabelOfAssignment σ) e k = 1 := by
  fin_cases k
  · have heq :
        (I.toAffineProjectionOuter.proj e 0).eval (I.localLabelOfAssignment σ e) =
          I.rightLabelOfAssignment σ (I.toAffineProjectionOuter.edgeVertex e 0) := by
      change firstProj.eval (I.localLabelOfAssignment σ e) = I.rightLabelOfAssignment σ (I.x0 e)
      ext j
      fin_cases j
      norm_num [localLabelOfAssignment, rightLabelOfAssignment, firstProj, AffineSurjMap.eval,
        AffineMapData.eval, Fin.sum_univ_two]
    simp [AffineProjectionOuter.edgeSatisfied, heq]
  · have heq :
        (I.toAffineProjectionOuter.proj e 1).eval (I.localLabelOfAssignment σ e) =
          I.rightLabelOfAssignment σ (I.toAffineProjectionOuter.edgeVertex e 1) := by
      change secondProj.eval (I.localLabelOfAssignment σ e) = I.rightLabelOfAssignment σ (I.x1 e)
      ext j
      fin_cases j
      norm_num [localLabelOfAssignment, rightLabelOfAssignment, secondProj, AffineSurjMap.eval,
        AffineMapData.eval, Fin.sum_univ_two]
    simp [AffineProjectionOuter.edgeSatisfied, heq]
  · have heq :
        (I.toAffineProjectionOuter.proj e 2).eval (I.localLabelOfAssignment σ e) =
          I.rightLabelOfAssignment σ (I.toAffineProjectionOuter.edgeVertex e 2) := by
      change
        (thirdProj (I.rhs e)).eval (I.localLabelOfAssignment σ e) =
          I.rightLabelOfAssignment σ (I.x2 e)
      ext j
      fin_cases j
      simp [localLabelOfAssignment, rightLabelOfAssignment, thirdProj, AffineSurjMap.eval,
        AffineMapData.eval]
      unfold Satisfied lhs at h
      rw [← h]
      ring_nf
      have htwo : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
      simp only [htwo, mul_zero, add_zero, zero_add]
    simp [AffineProjectionOuter.edgeSatisfied, heq]

/-- A satisfied Max-3LIN equation is covered by each induced projection-edge indicator. -/
theorem equationSatisfiedIndicator_le_edgeSatisfied
    (I : Max3LINInstance) (σ : I.Assignment) (e : I.Eq) (k : Fin 3) :
    I.equationSatisfiedIndicator σ e ≤
      (I.toAffineProjectionOuter).edgeSatisfied
        (I.localLabelOfAssignment σ) (I.rightLabelOfAssignment σ) e k := by
  classical
  by_cases h : I.Satisfied σ e
  · rw [equationSatisfiedIndicator, ite_eq_left h, I.edgeSatisfied_of_satisfied σ h k]
  · rw [equationSatisfiedIndicator, ite_eq_right h]
    exact (I.toAffineProjectionOuter).edgeSatisfied_nonneg
      (I.localLabelOfAssignment σ) (I.rightLabelOfAssignment σ) e k

/-- If all three projection edges of an equation are satisfied, the induced right assignment
satisfies that equation. -/
theorem satisfied_of_projection_equalities
    (I : Max3LINInstance)
    (labU : (I.toAffineProjectionOuter).LeftLabeling)
    (labV : (I.toAffineProjectionOuter).RightLabeling)
    {e : I.Eq}
    (h0 : (I.toAffineProjectionOuter.proj e 0).eval (labU e) =
      labV (I.toAffineProjectionOuter.edgeVertex e 0))
    (h1 : (I.toAffineProjectionOuter.proj e 1).eval (labU e) =
      labV (I.toAffineProjectionOuter.edgeVertex e 1))
    (h2 : (I.toAffineProjectionOuter.proj e 2).eval (labU e) =
      labV (I.toAffineProjectionOuter.edgeVertex e 2)) :
    I.Satisfied (I.rightAssignmentOfLabeling labV) e := by
  change firstProj.eval (labU e) = labV (I.x0 e) at h0
  change secondProj.eval (labU e) = labV (I.x1 e) at h1
  change (thirdProj (I.rhs e)).eval (labU e) = labV (I.x2 e) at h2
  have hx0 : labV (I.x0 e) (0 : Fin 1) = labU e (0 : Fin 2) := by
    have h := congrFun h0 (0 : Fin 1)
    simp at h
    exact h.symm
  have hx1 : labV (I.x1 e) (0 : Fin 1) = labU e (1 : Fin 2) := by
    have h := congrFun h1 (0 : Fin 1)
    simp at h
    exact h.symm
  have hx2 :
      labV (I.x2 e) (0 : Fin 1) =
        labU e (0 : Fin 2) + labU e (1 : Fin 2) + I.rhs e := by
    have h := congrFun h2 (0 : Fin 1)
    simp at h
    exact h.symm
  unfold Satisfied lhs rightAssignmentOfLabeling
  rw [hx0, hx1, hx2]
  ring_nf
  have htwo : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
  simp only [htwo, mul_zero, add_zero, zero_add]

/-- At each Max-3LIN equation, the three affine edge indicators are bounded by
`2 +` the induced equation-satisfaction indicator. -/
theorem sum_edgeSatisfied_le_two_add_equationSatisfiedIndicator
    (I : Max3LINInstance)
    (labU : (I.toAffineProjectionOuter).LeftLabeling)
    (labV : (I.toAffineProjectionOuter).RightLabeling)
    (e : I.Eq) :
    (∑ k : Fin 3,
      (I.toAffineProjectionOuter).edgeSatisfied labU labV e k) ≤
        2 + I.equationSatisfiedIndicator (I.rightAssignmentOfLabeling labV) e := by
  classical
  rw [Fin.sum_univ_three]
  by_cases h0 : (I.toAffineProjectionOuter.proj e 0).eval (labU e) =
      labV (I.toAffineProjectionOuter.edgeVertex e 0) <;>
    by_cases h1 : (I.toAffineProjectionOuter.proj e 1).eval (labU e) =
      labV (I.toAffineProjectionOuter.edgeVertex e 1) <;>
    by_cases h2 : (I.toAffineProjectionOuter.proj e 2).eval (labU e) =
      labV (I.toAffineProjectionOuter.edgeVertex e 2)
  · have hsat := I.satisfied_of_projection_equalities labU labV h0 h1 h2
    simp [AffineProjectionOuter.edgeSatisfied, equationSatisfiedIndicator, h0, h1, h2, hsat]
    norm_num
  all_goals
    by_cases hsat : I.Satisfied (I.rightAssignmentOfLabeling labV) e <;>
      simp [AffineProjectionOuter.edgeSatisfied, equationSatisfiedIndicator, h0, h1, h2, hsat] <;>
      norm_num

/--
The affine-projection value of the labels induced by a Max-3LIN assignment dominates the original
Max-3LIN value: each satisfied equation contributes to all three projection incidences.
-/
theorem value_le_affineProjectionValue_of_assignment
    (I : Max3LINInstance) (σ : I.Assignment) :
    I.value σ ≤
      (I.toAffineProjectionOuter).value
        (I.localLabelOfAssignment σ) (I.rightLabelOfAssignment σ) := by
  have hmono :
      Probability.avg (fun ek : I.Eq × Fin 3 => I.equationSatisfiedIndicator σ ek.1) ≤
        Probability.avg (fun ek : I.Eq × Fin 3 =>
          (I.toAffineProjectionOuter).edgeSatisfied
            (I.localLabelOfAssignment σ) (I.rightLabelOfAssignment σ) ek.1 ek.2) := by
    exact projectionAvg_le_avg_of_mono (fun ek =>
      I.equationSatisfiedIndicator_le_edgeSatisfied σ ek.1 ek.2)
  rw [Probability.avg_product_right_const] at hmono
  exact hmono

/-- Completeness transport from Max-3LIN assignments to affine-projection outer labelings. -/
theorem affineProjectionValue_ge_of_assignment_value_ge
    (I : Max3LINInstance) {η : ℝ} {σ : I.Assignment}
    (hσ : 1 - η ≤ I.value σ) :
    1 - η ≤
      (I.toAffineProjectionOuter).value
        (I.localLabelOfAssignment σ) (I.rightLabelOfAssignment σ) :=
  le_trans hσ (I.value_le_affineProjectionValue_of_assignment σ)

/-- Existential completeness transport from Max-3LIN to the affine-projection outer instance. -/
theorem exists_affineProjectionValue_ge_of_exists_assignment_value_ge
    (I : Max3LINInstance) {η : ℝ}
    (hσ : ∃ σ : I.Assignment, 1 - η ≤ I.value σ) :
    ∃ left right,
      1 - η ≤ (I.toAffineProjectionOuter).value left right := by
  rcases hσ with ⟨σ, hσ⟩
  exact ⟨I.localLabelOfAssignment σ, I.rightLabelOfAssignment σ,
    I.affineProjectionValue_ge_of_assignment_value_ge hσ⟩

/-- Any affine projection labeling is bounded by the right-label assignment value via the
`3p - 2` union-bound argument. -/
theorem affineProjectionValue_le_two_add_assignmentValue_div_three
    (I : Max3LINInstance) [Nonempty I.Eq]
    (labU : (I.toAffineProjectionOuter).LeftLabeling)
    (labV : (I.toAffineProjectionOuter).RightLabeling) :
    (I.toAffineProjectionOuter).value labU labV ≤
      (2 + I.value (I.rightAssignmentOfLabeling labV)) / 3 := by
  classical
  have hpoint : ∀ e : I.Eq,
      (∑ k : Fin 3, (I.toAffineProjectionOuter).edgeSatisfied labU labV e k) ≤
        2 + I.equationSatisfiedIndicator (I.rightAssignmentOfLabeling labV) e := by
    intro e
    exact I.sum_edgeSatisfied_le_two_add_equationSatisfiedIndicator labU labV e
  have havg :
      Probability.avg (fun e : I.Eq =>
        ∑ k : Fin 3, (I.toAffineProjectionOuter).edgeSatisfied labU labV e k) ≤
        Probability.avg (fun e : I.Eq =>
          2 + I.equationSatisfiedIndicator (I.rightAssignmentOfLabeling labV) e) := by
    exact projectionAvg_le_avg_of_mono hpoint
  rw [Probability.avg_const_add] at havg
  calc
    (I.toAffineProjectionOuter).value labU labV =
        Probability.avg (fun e : I.Eq =>
          ∑ k : Fin 3, (I.toAffineProjectionOuter).edgeSatisfied labU labV e k) / 3 := by
      rw [AffineProjectionOuter.value]
      have h := Probability.avg_product_right_eq_avg_sum_div
        (α := I.Eq) (β := Fin 3)
        (fun e k => (I.toAffineProjectionOuter).edgeSatisfied labU labV e k)
      norm_num at h
      exact h
    _ ≤ (2 + I.value (I.rightAssignmentOfLabeling labV)) / 3 := by
      exact div_le_div_of_nonneg_right havg (by norm_num)

/-- Max-3LIN soundness transfers to the base affine projection game with value
`5/6 + η/3`. -/
theorem affineProjectionValue_le_of_max3LIN_sound
    (I : Max3LINInstance) [Nonempty I.Eq] {η : ℝ}
    (hSound : ∀ σ : I.Assignment, I.value σ ≤ 1 / 2 + η)
    (labU : (I.toAffineProjectionOuter).LeftLabeling)
    (labV : (I.toAffineProjectionOuter).RightLabeling) :
    (I.toAffineProjectionOuter).value labU labV ≤ 5 / 6 + η / 3 := by
  have hbase := I.affineProjectionValue_le_two_add_assignmentValue_div_three labU labV
  have hσ := hSound (I.rightAssignmentOfLabeling labV)
  calc
    (I.toAffineProjectionOuter).value labU labV ≤
        (2 + I.value (I.rightAssignmentOfLabeling labV)) / 3 := hbase
    _ ≤ (2 + (1 / 2 + η)) / 3 := by
      have hsum : 2 + I.value (I.rightAssignmentOfLabeling labV) ≤ 2 + (1 / 2 + η) := by
        linarith
      exact div_le_div_of_nonneg_right hsum (by norm_num)
    _ = 5 / 6 + η / 3 := by
      ring

/-- The affine projection instance built from a bounded-occurrence Max-3LIN instance has bounded
right degree, with a factor `3` loss for possible repeated variables inside one equation. -/
theorem rightDegreeBound_toAffineProjectionOuter
    (I : Max3LINInstance) {Δ : ℕ} (hΔ : I.OccurrenceBound Δ) :
    (I.toAffineProjectionOuter).RightDegreeBound (3 * Δ) := by
  classical
  intro v
  let occ : Finset I.Eq :=
    Finset.univ.filter fun e : I.Eq =>
      I.x0 e = v ∨ I.x1 e = v ∨ I.x2 e = v
  have hsubset : (I.toAffineProjectionOuter).rightIncidences v ⊆ occ.product Finset.univ := by
    intro uk huk
    rw [AffineProjectionOuter.mem_rightIncidences_iff] at huk
    rcases uk with ⟨e, k⟩
    fin_cases k
    · change I.x0 e = v at huk
      exact Finset.mem_product.mpr ⟨by simp [occ, huk], Finset.mem_univ _⟩
    · change I.x1 e = v at huk
      exact Finset.mem_product.mpr ⟨by simp [occ, huk], Finset.mem_univ _⟩
    · change I.x2 e = v at huk
      exact Finset.mem_product.mpr ⟨by simp [occ, huk], Finset.mem_univ _⟩
  calc
    ((I.toAffineProjectionOuter).rightIncidences v).card ≤ (occ.product Finset.univ).card :=
      Finset.card_le_card hsubset
    _ = occ.card * 3 := by
      simp [Fintype.card_fin]
    _ ≤ Δ * 3 := Nat.mul_le_mul_right 3 (hΔ v)
    _ = 3 * Δ := by
      omega

end Max3LINInstance

universe u v w

/--
External bounded-occurrence Max-3LIN hardness interface.

This is intentionally an interface rather than a local theorem: formalizing the PCP theorem itself
is a separate project.  The affine projection construction above is the local, non-circular step
that this hardness input feeds.
-/
structure BoundedOccurrenceMax3LINHardness
    (Source : Type w) (IsYes : Source → Prop) where
  reduce : (η : ℝ) → 0 < η → Source → Max3LINInstance.{u, v}
  occurrenceBound : (η : ℝ) → 0 < η → ℕ
  completeness :
    ∀ (η : ℝ) (hη : 0 < η) (φ : Source),
      IsYes φ →
        ∃ σ : (reduce η hη φ).Assignment,
          1 - η ≤ (reduce η hη φ).value σ
  soundness :
    ∀ (η : ℝ) (hη : 0 < η) (φ : Source),
      ¬ IsYes φ →
        ∀ σ : (reduce η hη φ).Assignment,
          (reduce η hη φ).value σ ≤ 1 / 2 + η
  boundedOccurrence :
    ∀ (η : ℝ) (hη : 0 < η) (φ : Source),
      (reduce η hη φ).OccurrenceBound (occurrenceBound η hη)

namespace BoundedOccurrenceMax3LINHardness

variable {Source : Type w} {IsYes : Source → Prop}

/-- The base affine projection outer instance produced from the Max-3LIN reduction. -/
def affineProjectionOuter
    (H : BoundedOccurrenceMax3LINHardness.{u, v, w} Source IsYes)
    (η : ℝ) (hη : 0 < η) (φ : Source) : AffineProjectionOuter 2 3 :=
  (H.reduce η hη φ).toAffineProjectionOuter

/-- Bounded occurrence gives bounded right degree for the base affine projection outer instance. -/
theorem affineProjectionOuter_rightDegreeBound
    (H : BoundedOccurrenceMax3LINHardness.{u, v, w} Source IsYes)
    (η : ℝ) (hη : 0 < η) (φ : Source) :
    (H.affineProjectionOuter η hη φ).RightDegreeBound
      (3 * H.occurrenceBound η hη) := by
  exact (H.reduce η hη φ).rightDegreeBound_toAffineProjectionOuter
    (H.boundedOccurrence η hη φ)

/-- Yes-case Max-3LIN completeness transports to the base affine projection outer instance. -/
theorem affineProjectionOuter_completeness
    (H : BoundedOccurrenceMax3LINHardness.{u, v, w} Source IsYes)
    (η : ℝ) (hη : 0 < η) (φ : Source)
    (hyes : IsYes φ) :
    ∃ labU : (H.affineProjectionOuter η hη φ).LeftLabeling,
    ∃ labV : (H.affineProjectionOuter η hη φ).RightLabeling,
      1 - η ≤ (H.affineProjectionOuter η hη φ).value labU labV := by
  rcases H.completeness η hη φ hyes with ⟨σ, hσ⟩
  exact (H.reduce η hη φ).exists_affineProjectionValue_ge_of_exists_assignment_value_ge
    ⟨σ, hσ⟩

/-- No-case Max-3LIN soundness transports to the base affine projection outer instance. -/
theorem affineProjectionOuter_soundness
    (H : BoundedOccurrenceMax3LINHardness.{u, v, w} Source IsYes)
    (η : ℝ) (hη : 0 < η) (φ : Source)
    [Nonempty (H.reduce η hη φ).Eq]
    (hno : ¬ IsYes φ)
    (labU : (H.affineProjectionOuter η hη φ).LeftLabeling)
    (labV : (H.affineProjectionOuter η hη φ).RightLabeling) :
    (H.affineProjectionOuter η hη φ).value labU labV ≤ 5 / 6 + η / 3 := by
  exact (H.reduce η hη φ).affineProjectionValue_le_of_max3LIN_sound
    (H.soundness η hη φ hno) labU labV

end BoundedOccurrenceMax3LINHardness

end

end UniqueGames.ConstantRegime
